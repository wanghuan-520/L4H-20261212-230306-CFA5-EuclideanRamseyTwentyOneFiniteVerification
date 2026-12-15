import Mathlib
import RamseyGapCheck

def chainBound (residue : ℕ → ℕ) (period bound : ℕ) : ℕ → List ℕ → Bool
  | prev, [] => decide (period ≤ prev+bound)
  | prev, k::tail =>
      let next := residue k
      (k < 21 : Bool) && decide (next ≤ prev+bound) && chainBound residue period bound next tail

theorem chainCrossing (residue : ℕ → ℕ) (period bound a b prior : ℕ) (indices : List ℕ)
    (hprior : prior ≤ a) (hb : b ≤ period)
    (empty : ∀ k < 21, ¬ (a < residue k ∧ residue k < b))
    (check : chainBound residue period bound prior indices = true) :
    b ≤ a+bound := by
  induction indices generalizing prior with
  | nil =>
    have hh : period ≤ prior+bound := of_decide_eq_true check
    omega
  | cons k tail ih =>
    simp only [chainBound, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨hk, hnext⟩, htail⟩ := check
    by_cases h : residue k ≤ a
    · exact ih _ h htail
    · have he := empty k hk
      omega

def packedChainBound (residue : ℕ → ℕ) (period bound : ℕ) :
    ℕ → ℕ → ℕ → Bool
  | 0, _, prev => decide (period ≤ prev+bound)
  | fuel+1, code, prev =>
    if code = 0 then decide (period ≤ prev+bound)
    else
      let k := code % 32
      let next := residue k
      decide (k < 21) && decide (next ≤ prev+bound) &&
        packedChainBound residue period bound fuel (code/32) next

def unpackChain : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel+1, code =>
    if code = 0 then [] else code%32 :: unpackChain fuel (code/32)

theorem packedChainBound_eq (residue : ℕ → ℕ) (period bound fuel code prev : ℕ) :
    packedChainBound residue period bound fuel code prev =
      chainBound residue period bound prev (unpackChain fuel code) := by
  induction fuel generalizing code prev with
  | zero => rfl
  | succ fuel ih =>
    simp only [packedChainBound, unpackChain]
    split
    · rfl
    · simp only [chainBound, ih]

def packedCellBound (p sample i j w bound code : ℕ) : Bool :=
  packedChainBound (natResidue p sample i j w) (10*(j-i)*p) bound 9 code 0

def blockCells (start count : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range' start count).flatMap fun j =>
    (List.range j).flatMap fun i =>
      (List.range (j-i)).map fun w => (i,j,w)

def packedBlockBound (p sample num den start count : ℕ) (codes : List ℕ) : Bool :=
  let cells := blockCells start count
  decide (codes.length = cells.length) &&
    (cells.zip codes).all (fun ((i,j,w),code) =>
      packedCellBound p sample i j w (num*(10*(j-i))/den) code)

private theorem natSortedPair_gap {xs : List ℕ} (hs : xs.Pairwise (· ≤ ·))
    {a b : ℕ} (hab : (a, b) ∈ xs.zip xs.tail) :
    a ∈ xs ∧ b ∈ xs ∧ a ≤ b ∧ ∀ c ∈ xs, ¬ (a < c ∧ c < b) := by
  induction xs with
  | nil => simp at hab
  | cons x xs ih =>
    cases xs with
    | nil => simp at hab
    | cons y ys =>
      have hs' := List.pairwise_cons.mp hs
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hab
      rcases hab with he | hr
      · cases he
        refine ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
          hs'.1 _ List.mem_cons_self, ?_⟩
        intro c hc hac
        simp only [List.mem_cons] at hc
        rcases hc with rfl | rfl | hc
        · exact lt_irrefl _ hac.1
        · exact lt_irrefl _ hac.2
        · exact not_lt_of_ge ((List.pairwise_cons.mp hs'.2).1 _ hc) hac.2
      · obtain ⟨ha, hb, hle, hnone⟩ := ih hs'.2 hr
        refine ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb, hle, ?_⟩
        intro c hc hac
        simp only [List.mem_cons] at hc
        exact hc.elim (fun hc' => not_lt_of_ge (hc'.symm ▸ hs'.1 _ ha) hac.1)
          (fun hc' => hnone c (List.mem_cons.mpr hc') hac)


private theorem checkedPairs {xs : List ℕ} {period bound : ℕ}
    (hcheck : ∀ e ∈ (xs ++ [period]).zip (xs ++ [period]).tail, e.2 ≤ e.1+bound)
    (hn : xs ≠ []) :
    gapResult period bound xs = true := by
  have aux (l : List ℕ) (first : ℕ)
      (check : ∀ e ∈ (first::l ++ [period]).zip (first::l ++ [period]).tail,
        e.2 ≤ e.1+bound) : natGapBound period bound 0 first l = true := by
    induction l generalizing first with
    | nil =>
      have h := check (first,period) (by simp)
      simpa [natGapBound] using (show period ≤ bound + first from by omega)
    | cons next tail ih =>
      simp only [natGapBound, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · have h := check (first,next) (by simp)
        simpa [Nat.add_comm] using h
      · apply ih
        intro e he
        apply check e
        simpa only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.mem_cons] using Or.inr he
  cases xs with
  | nil => exact (hn rfl).elim
  | cons first tail => exact aux tail first hcheck

private theorem chainImpliesGaps (res : ℕ → ℕ) (period bound : ℕ)
    (xs : List ℕ) (hs : xs.Pairwise (· ≤ ·))
    (hmem : ∀ x, x ∈ xs ↔ ∃ t < 21, res t = x)
    (hlt : ∀ t, res t < period) (indices : List ℕ)
    (check : chainBound res period bound 0 indices = true) :
    gapResult period bound xs = true := by
  have hsorted : (xs ++ [period]).Pairwise (· ≤ ·) := by
    apply List.pairwise_append.mpr
    refine ⟨hs, by simp, ?_⟩
    intro a ha b hb
    obtain rfl := List.mem_singleton.mp hb
    obtain ⟨t,_,rfl⟩ := (hmem a).mp ha
    exact (hlt t).le
  have hbound : ∀ e ∈ (xs ++ [period]).zip (xs ++ [period]).tail, e.2 ≤ e.1+bound := by
    rintro ⟨a,b⟩ he
    obtain ⟨_, hb, _, hEmpty⟩ := natSortedPair_gap hsorted he
    have hbP : b ≤ period := by
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨t,_,rfl⟩ := (hmem b).mp hb
        exact (hlt t).le
      · rw [List.mem_singleton.mp hb]
    exact chainCrossing res period bound a b 0 indices (Nat.zero_le _) hbP
      (fun k hk => hEmpty (res k) (List.mem_append_left _ ((hmem _).mpr ⟨k,hk,rfl⟩))) check
  have hne : xs ≠ [] := List.ne_nil_of_mem ((hmem _).mpr ⟨0,by omega,rfl⟩)
  exact checkedPairs hbound hne

theorem packedCellBound_sound {p sample i j w bound code : ℕ}
    (hp : 0 < p) (hij : i < j)
    (check : packedCellBound p sample i j w bound code = true) :
    natCellBound p sample i j w bound = true := by
  let period := 10*(j-i)*p
  let res := natResidue p sample i j w
  have hP : 0 < period := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hij)) hp
  have hs : (natValues p sample i j w).Pairwise (· ≤ ·) := List.pairwise_insertionSort (· ≤ ·) _
  have hm (x : ℕ) : x ∈ natValues p sample i j w ↔ ∃ t < 21, res t = x := by
    simp only [natValues, List.mem_insertionSort, List.mem_map, List.mem_range, res]
  have hcheck : chainBound res period bound 0 (unpackChain 9 code) = true := by
    rw [← packedChainBound_eq]
    exact check
  rw [natCellBound]
  exact chainImpliesGaps res period bound (natValues p sample i j w) hs hm
    (fun t => Nat.mod_lt _ hP) (unpackChain 9 code) hcheck

private theorem zip_has_right {α β : Type*} {xs : List α} {ys : List β}
    (h : xs.length = ys.length) {x : α} (hx : x ∈ xs) :
    ∃ y, (x,y) ∈ xs.zip ys := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hj : i < ys.length := by omega
  have hzip : i < (xs.zip ys).length := by simp [h, hj]
  exact ⟨ys[i], by simpa [List.getElem_zip] using List.getElem_mem (l := xs.zip ys) hzip⟩

private theorem blockList_sound
    (p sample num den : ℕ) (hp : 0 < p)
    (cells : List (ℕ × ℕ × ℕ)) (codes : List ℕ)
    (hlen : cells.length = codes.length)
    (hij : ∀ i j w, (i,j,w) ∈ cells → i < j)
    (hEach : (cells.zip codes).all (fun ((i,j,w),code) =>
      packedCellBound p sample i j w (num*(10*(j-i))/den) code) = true) :
    cells.all (fun (i,j,w) => natCellBound p sample i j w (num*(10*(j-i))/den)) = true := by
  apply List.all_eq_true.mpr
  rintro ⟨i,j,w⟩ hm
  obtain ⟨code,hCode⟩ := zip_has_right hlen hm
  have hc := List.all_eq_true.mp hEach _ hCode
  exact packedCellBound_sound hp (hij i j w hm) hc

theorem packedBlockBound_sound {p sample num den start count : ℕ} {codes : List ℕ}
    (hp : 0 < p) (check : packedBlockBound p sample num den start count codes = true) :
    (blockCells start count).all (fun (i,j,w) =>
      natCellBound p sample i j w (num*(10*(j-i))/den)) = true := by
  simp only [packedBlockBound, Bool.and_eq_true, decide_eq_true_eq] at check
  exact blockList_sound p sample num den hp (blockCells start count) codes check.1.symm
    (by
      intro i j w hm
      unfold blockCells at hm
      simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at hm
      obtain ⟨j', _, i', hi, w', _, he₁, he₂, _⟩ := hm
      subst i'
      subst j'
      exact hi) check.2
