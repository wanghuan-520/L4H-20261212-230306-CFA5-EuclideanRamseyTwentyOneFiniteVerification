import Chain

def periodicCover (r : ℕ → ℤ) (p b : ℤ) : Prop :=
  ∀ x : ℤ, ∃ k < 21, ∃ m : ℤ, 0 ≤ x - (r k + m*p) ∧ x - (r k + m*p) < b

theorem periodicCover_translate {r s : ℕ → ℤ} {p b c : ℤ}
    (h : periodicCover r p b)
    (hmap : ∀ k < 21, ∃ j < 21, ∃ d : ℤ, s j = r k - c + d*p) :
    periodicCover s p b := by
  intro x
  obtain ⟨k, hk, m, h0, hb⟩ := h (x+c)
  obtain ⟨j, hj, d, he⟩ := hmap k hk
  refine ⟨j, hj, m-d, ?_⟩
  have e : x - (s j + (m-d)*p) = x+c - (r k + m*p) := by rw [he]; ring
  rw [e]
  exact ⟨h0, hb⟩

private theorem chainCoversNat (r : ℕ → ℕ) (p b : ℕ)
    (l : List ℕ) (x j : ℕ) (hj : j < 21) (hx : r j ≤ x) (hp : x < p)
    (hc : chainBound r p b (r j) l = true) :
    ∃ k < 21, r k ≤ x ∧ x < r k + b := by
  induction l generalizing j with
  | nil =>
    have h : p ≤ r j + b := of_decide_eq_true hc
    exact ⟨j,hj,hx,hp.trans_le h⟩
  | cons k ks ih =>
    simp only [chainBound, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hk,hstep⟩,htail⟩ := hc
    by_cases h : r k ≤ x
    · exact ih k hk h htail
    · exact ⟨j,hj,hx,(Nat.lt_of_not_ge h).trans_le hstep⟩

theorem periodicCover_of_chain {r : ℕ → ℕ} {p b : ℕ}
    (hp : 0 < p) (hzero : r 0 = 0) (l : List ℕ)
    (hc : chainBound r p b 0 l = true) :
    periodicCover (fun k => (r k : ℤ)) p b := by
  intro x
  let y := x % (p : ℤ)
  have hpi : (0 : ℤ) < p := by exact_mod_cast hp
  have hy0 : 0 ≤ y := Int.emod_nonneg _ hpi.ne'
  have hyL : y < (p : ℤ) := Int.emod_lt_of_pos _ hpi
  have hyN : y.toNat < p := by omega
  obtain ⟨k,hk,hlo,hhi⟩ := chainCoversNat r p b l y.toNat 0 (by omega)
    (by simp [hzero]) hyN (by simpa [hzero] using hc)
  refine ⟨k,hk,x / (p : ℤ),?_⟩
  have he : x - ((r k : ℤ) + (x / (p : ℤ))*(p : ℤ)) = y - (r k : ℤ) := by
    dsimp [y]
    rw [Int.emod_def]
    ring
  rw [he]
  omega

theorem periodicCover_gap {r : ℕ → ℤ} {p b a c : ℤ}
    (h : periodicCover r p b) (ha : 0 ≤ a) (hc : c ≤ p)
    (hr : ∀ k < 21, 0 ≤ r k ∧ r k < p)
    (he : ∀ k < 21, ¬ (a < r k ∧ r k < c)) :
    c ≤ a + b := by
  by_contra hn
  obtain ⟨k,hk,m,h₀,hh⟩ := h (c-1)
  obtain ⟨hr₀,hrp⟩ := hr k hk
  have hleft : a < r k + m*p := by omega
  have hright : r k + m*p < c := by omega
  have hp : 0 < p := hr₀.trans_lt hrp
  have hm₀ : 0 ≤ m := by
    by_contra hm
    have hmp : m*p ≤ (-1 : ℤ)*p := mul_le_mul_of_nonneg_right (by omega) hp.le
    omega
  have hm₁ : m ≤ 0 := by
    by_contra hm
    have hmp : (1 : ℤ)*p ≤ m*p := mul_le_mul_of_nonneg_right (by omega) hp.le
    omega
  have hm : m = 0 := le_antisymm hm₁ hm₀
  subst m
  simp only [zero_mul, add_zero] at hleft hright
  exact he k hk ⟨hleft,hright⟩

theorem periodicCover_reflect_quadratic (a b p bound d : ℤ)
    (h : periodicCover (fun k => (-a*(k : ℤ)^2 + b*(k : ℤ)) % p) p bound) :
    periodicCover (fun k => (-a*(k : ℤ)^2 + (40*a-b+d*p)*(k : ℤ)) % p) p bound := by
  let q : ℤ → ℤ := fun k => -a*k^2 + b*k
  apply periodicCover_translate (c := q 20) h
  intro k hk
  let j := 20-k
  have hj : j < 21 := by dsimp [j]; omega
  have hs : (j : ℤ) = 20-(k : ℤ) := by dsimp [j]; omega
  let v : ℤ := -a*(j : ℤ)^2 + (40*a-b+d*p)*(j : ℤ)
  have hv : v = q k-q 20+d*(j : ℤ)*p := by
    dsimp [v, q]
    rw [hs]
    ring
  refine ⟨j,hj,d*(j : ℤ)+(q k)/p-v/p,?_⟩
  change v%p = (q k)%p-q 20+(d*(j : ℤ)+(q k)/p-v/p)*p
  rw [Int.emod_def, Int.emod_def]
  linear_combination hv

private theorem rotationNatResidue_eq {p sample i j w k : ℕ}
    (hij : i ≤ j) (hw : w ≤ j-i) (hk : k ≤ i+j+10*p) :
    (natResidue p sample i j w k : ℤ) = intResidue p sample i j w k := by
  unfold natResidue intResidue
  dsimp only
  rw [Int.natCast_emod]
  push_cast [Nat.cast_sub hij, Nat.cast_sub hw, Nat.cast_sub hk]
  have hNumerator :
      (sample : ℤ) * ((j : ℤ)-i) * k * ((i : ℤ)+j+10*p-k) +
        10*(p : ℤ)*((j : ℤ)-i-w)*k =
      (-(sample : ℤ)*((j : ℤ)-i)*(k : ℤ)^2 -
        (10*(p : ℤ)*w-(sample : ℤ)*((j : ℤ)-i)*((i : ℤ)+j))*k) +
      ((sample : ℤ)*k+k)*(10*((j : ℤ)-i)*p) := by ring
  rw [hNumerator, Int.add_mul_emod_self_right]


theorem periodicCover_congr {r s : ℕ → ℤ} {p b : ℤ}
    (he : ∀ k < 21, r k = s k) (h : periodicCover r p b) :
    periodicCover s p b := by
  intro x
  obtain ⟨k,hk,m,hh⟩ := h x
  exact ⟨k,hk,m,by simpa only [he k hk] using hh⟩

theorem natResidueCover_reflect {p sample i j w b : ℕ}
    (hp : 9 ≤ p) (hij : i < j) (hj : j ≤ 20) (hw : w < j-i)
    (h : periodicCover (fun k => (natResidue p sample i j w k : ℤ)) (10*(j-i)*p : ℕ) b) :
    periodicCover (fun k => (natResidue p sample (20-j) (20-i) (if w = 0 then 0 else j-i-w) k : ℤ))
      (10*(j-i)*p : ℕ) b := by
  let i' := 20-j
  let j' := 20-i
  let w' := if w = 0 then 0 else j-i-w
  let a : ℤ := (sample : ℤ)*((j : ℤ)-i)
  let β : ℤ := a*((i : ℤ)+j)-10*p*w
  let period : ℤ := 10*((j : ℤ)-i)*p
  have hpCast : ((10*(j-i)*p : ℕ) : ℤ) = period := by
    dsimp [period]
    push_cast [Nat.cast_sub hij.le]
    rfl
  rw [hpCast] at h ⊢
  have hraw : periodicCover (fun k => (-a*(k : ℤ)^2+β*(k : ℤ))%period) period b := by
    apply periodicCover_congr _ h
    intro k hk
    rw [rotationNatResidue_eq hij.le hw.le (by omega)]
    unfold intResidue
    dsimp [a, β, period]
    congr 1
    ring
  let d : ℤ := if w = 0 then 0 else -1
  have hraw' := periodicCover_reflect_quadratic a β period b d hraw
  apply periodicCover_congr _ hraw'
  intro k hk
  have hi'j' : i' ≤ j' := by dsimp [i',j']; omega
  have hw' : w' ≤ j'-i' := by dsimp [w',i',j']; split <;> omega
  have hi' : (i' : ℤ) = 20-(j : ℤ) := by dsimp [i']; omega
  have hj' : (j' : ℤ) = 20-(i : ℤ) := by dsimp [j']; omega
  change _ = (natResidue p sample i' j' w' k : ℤ)
  rw [rotationNatResidue_eq hi'j' hw' (by omega)]
  unfold intResidue
  dsimp only
  rw [hi',hj']
  dsimp [a, β, period]
  have hper : 10*((20-(i : ℤ))-(20-(j : ℤ)))*p = 10*((j : ℤ)-i)*p := by ring
  rw [hper]
  congr 1
  by_cases hwz : w = 0
  · simp only [d, w', hwz, ↓reduceIte, Nat.cast_zero]
    ring
  · have hcast : (w' : ℤ) = (j : ℤ)-i-w := by
      dsimp [w']
      rw [if_neg hwz, Nat.cast_sub hw.le, Nat.cast_sub hij.le]
    rw [hcast]
    simp only [d, ite_eq_right hwz]
    ring

theorem natCellBound_of_periodicCover {p sample i j w bound : ℕ}
    (hp : 0 < p) (hij : i < j)
    (h : periodicCover (fun k => (natResidue p sample i j w k : ℤ))
      (10*(j-i)*p : ℕ) bound) :
    natCellBound p sample i j w bound = true := by
  let period := 10*(j-i)*p
  let res := natResidue p sample i j w
  let xs := natValues p sample i j w
  have hP : 0 < period := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hij)) hp
  have hs : xs.Pairwise (· ≤ ·) := List.pairwise_insertionSort (· ≤ ·) _
  have hm (x : ℕ) : x ∈ xs ↔ ∃ t < 21, res t = x := by
    simp only [xs, natValues, List.mem_insertionSort, List.mem_map, List.mem_range, res]
  have hr (k : ℕ) : res k < period := Nat.mod_lt _ hP
  have hsorted : (xs ++ [period]).Pairwise (· ≤ ·) := by
    apply List.pairwise_append.mpr
    refine ⟨hs, by simp, ?_⟩
    intro a ha b hb
    obtain rfl := List.mem_singleton.mp hb
    obtain ⟨k,_,rfl⟩ := (hm a).mp ha
    exact (hr k).le
  have hbound : ∀ e ∈ (xs ++ [period]).zip (xs ++ [period]).tail, e.2 ≤ e.1+bound := by
    rintro ⟨a,b⟩ he
    obtain ⟨_, hb, _, hEmpty⟩ := natSortedPair_gap hsorted he
    have hbP : b ≤ period := by
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨k,_,rfl⟩ := (hm b).mp hb
        exact (hr k).le
      · rw [List.mem_singleton.mp hb]
    have hbZ : (b : ℤ) ≤ a + (bound : ℤ) := by
      apply periodicCover_gap h (by omega) (by exact_mod_cast hbP)
      · intro k _
        exact ⟨by omega, by exact_mod_cast hr k⟩
      · intro k hk hkBetween
        apply hEmpty (res k) (List.mem_append_left _ ((hm _).mpr ⟨k,hk,rfl⟩))
        exact ⟨by exact_mod_cast hkBetween.1, by exact_mod_cast hkBetween.2⟩
    exact_mod_cast hbZ
  exact checkedPairs hbound (List.ne_nil_of_mem ((hm _).mpr ⟨0,by omega,rfl⟩))

def halfCells (start count : ℕ) : List (ℕ × ℕ × ℕ) :=
  (blockCells start count).filter fun (i,j,_) => decide (i+j ≤ 20)

def halfPackedBlock (p sample num den start count : ℕ) (codes : List ℕ) : Bool :=
  let cells := halfCells start count
  decide (codes.length = cells.length) &&
    (cells.zip codes).all fun ((i,j,w),code) =>
      packedCellBound p sample i j w (num*(10*(j-i))/den) code

def halfBlock (p sample num den start count : ℕ) : Bool :=
  (blockCells start count).all fun (i,j,w) =>
    if i+j ≤ 20 then natCellBound p sample i j w (num*(10*(j-i))/den) else true

theorem halfBlock_append (p sample num den start a b : ℕ)
    (ha : halfBlock p sample num den start a = true)
    (hb : halfBlock p sample num den (start+a) b = true) :
    halfBlock p sample num den start (a+b) = true := by
  unfold halfBlock blockCells at *
  rw [← List.range'_append_1, List.flatMap_append, List.all_append, ha, hb]
  rfl

private theorem blockCells_mem (start count i j w : ℕ) :
    (i,j,w) ∈ blockCells start count ↔ start ≤ j ∧ j < start+count ∧ i < j ∧ w < j-i := by
  simp only [blockCells, List.mem_flatMap, List.mem_range'_1, List.mem_range, List.mem_map,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, rfl, rfl, rfl⟩
    exact ⟨ha.1,ha.2,hb,hc⟩
  · rintro ⟨ha,hb,hi,hw⟩
    exact ⟨j,⟨ha,hb⟩,i,hi,w,hw,rfl,rfl,rfl⟩

theorem halfPackedBlock_sound {p sample num den start count : ℕ} {codes : List ℕ}
    (hp : 0 < p) (h : halfPackedBlock p sample num den start count codes = true) :
    halfBlock p sample num den start count = true := by
  simp only [halfPackedBlock, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  unfold halfBlock
  apply List.all_eq_true.mpr
  rintro ⟨i,j,w⟩ hm
  simp only
  split
  · rename_i hc
    have hm' : (i,j,w) ∈ halfCells start count := by simp [halfCells, hm, hc]
    obtain ⟨code,hcode⟩ := zip_has_right h.1.symm hm'
    have hij : i < j := ((blockCells_mem start count i j w).mp hm).2.2.1
    have hcheck : packedCellBound p sample i j w (num*(10*(j-i))/den) code = true :=
      h.2 ((i,j,w),code) hcode
    exact packedCellBound_sound hp hij hcheck
  · rfl

theorem covers_of_natCellBound {p sample i j w bound : ℕ}
    (hp : 0 < p) (hij : i < j)
    (h : natCellBound p sample i j w bound = true) :
    periodicCover (fun k => (natResidue p sample i j w k : ℤ))
      (10*(j-i)*p : ℕ) bound := by
  let period := 10*(j-i)*p
  let res := natResidue p sample i j w
  let xs := natValues p sample i j w
  have hP : 0 < period := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hij)) hp
  have hzero : res 0 = 0 := by simp [res,natResidue]
  have hm (a : ℕ) : a ∈ xs ↔ ∃ k < 21, res k = a := by
    simp only [xs,natValues,List.mem_insertionSort,List.mem_map,List.mem_range,res]
  have hs : xs.Pairwise (· ≤ ·) := List.pairwise_insertionSort (· ≤ ·) _
  have hchain (t : List ℕ) (a : ℕ)
      (hr : ∀ x ∈ t, ∃ k < 21, res k = x)
      (h : natGapBound period bound 0 a t = true) :
      ∃ l, chainBound res period bound a l = true := by
    induction t generalizing a with
    | nil =>
      refine ⟨[], ?_⟩
      simpa [natGapBound,chainBound,Nat.add_comm] using h
    | cons x t ih =>
      obtain ⟨k,hk,hkx⟩ := hr x (by simp)
      simp only [natGapBound, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨l,hl⟩ := ih x (fun y hy => hr y (by simp [hy])) h.2
      refine ⟨k::l, ?_⟩
      simp only [chainBound, Bool.and_eq_true, decide_eq_true_eq,hkx]
      exact ⟨⟨hk,by omega⟩,hl⟩
  have hfirst : xs.head? = some 0 := by
    cases he : xs with
    | nil => have := (hm 0).mpr ⟨0, by omega, hzero⟩; simp [he] at this
    | cons a t =>
      have hcontains := (hm 0).mpr ⟨0, by omega, hzero⟩
      rw [he] at hs hcontains
      have ha : a = 0 := by
        rcases List.mem_cons.mp hcontains with h0 | ht
        · exact h0.symm
        · exact Nat.le_zero.mp ((List.pairwise_cons.mp hs).1 0 ht)
      simp [ha]
  cases he : xs with
  | nil => simp [he] at hfirst
  | cons a t =>
    have ha : a = 0 := by simpa [he] using hfirst
    subst a
    change gapResult period bound xs = true at h
    rw [he] at h
    obtain ⟨l,hl⟩ := hchain t 0
      (fun x hx => (hm x).mp (by rw [he]; simp [hx])) h
    exact periodicCover_of_chain hP hzero l hl

theorem allCells_of_halfBlock {p sample num den : ℕ}
    (hp : 9 ≤ p) (h : halfBlock p sample num den 0 21 = true) :
    (cellIndices 21).all (fun (i,j,w) =>
      natCellBound p sample i j w (num*(10*(j-i))/den)) = true := by
  unfold halfBlock at h
  have hleft (i j w : ℕ) (hj : j < 21) (hi : i < j) (hw : w < j-i) (hs : i+j ≤ 20) :
      natCellBound p sample i j w (num*(10*(j-i))/den) = true := by
    have hm := (blockCells_mem 0 21 i j w).mpr ⟨Nat.zero_le _,hj,hi,hw⟩
    have hh := List.all_eq_true.mp h (i,j,w) hm
    simpa only [ite_eq_left hs] using hh
  apply List.all_eq_true.mpr
  rintro ⟨i,j,w⟩ hm
  have hm' : (i,j,w) ∈ blockCells 0 21 := by
    simpa only [blockCells, cellIndices, List.range_eq_range'] using hm
  obtain ⟨_,hj,hi,hw⟩ := (blockCells_mem ..).mp hm'
  by_cases hs : i+j ≤ 20
  · exact hleft i j w hj hi hw hs
  · let i' := 20-j
    let j' := 20-i
    let w' := if w = 0 then 0 else j-i-w
    have hi' : i' < j' := by dsimp [i',j']; omega
    have hj' : j' < 21 := by dsimp [j']; omega
    have he : j'-i' = j-i := by dsimp [i',j']; omega
    have hw' : w' < j'-i' := by
      rw [he]
      dsimp [w']
      split <;> omega
    have hs' : i'+j' ≤ 20 := by dsimp [i',j']; omega
    have href := hleft i' j' w' hj' hi' hw' hs'
    have hcov := covers_of_natCellBound (by omega : 0 < p) hi' href
    have hout := natResidueCover_reflect hp hi' (by omega) hw' hcov
    have ei : 20-j' = i := by dsimp [j']; omega
    have ej : 20-i' = j := by dsimp [i']; omega
    have ew : (if w' = 0 then 0 else j'-i'-w') = w := by
      rw [he]
      dsimp [w']
      split
      · rename_i hz
        simp [hz]
      · rename_i hn
        rw [ite_eq_right (by omega : j-i-w ≠ 0)]
        omega
    rw [ei,ej,ew,he] at hout
    exact natCellBound_of_periodicCover (by omega) hi hout
