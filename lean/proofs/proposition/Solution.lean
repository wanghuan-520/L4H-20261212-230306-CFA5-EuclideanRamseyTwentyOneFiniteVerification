import Target
import RamseyGapCheck
import RamseyCoverageFacts
import RamseyCompactGapRows
import RamseyCompactGapCheck

open scoped Int

private theorem residue_nonneg {p : ℝ} (hp : 0 < p) (x : ℝ) :
    0 ≤ ramseyResidue p x := by
  unfold ramseyResidue
  have h := (le_div_iff₀ hp).mp (Int.floor_le (x / p))
  linarith

private theorem residue_lt {p : ℝ} (hp : 0 < p) (x : ℝ) :
    ramseyResidue p x < p := by
  unfold ramseyResidue
  have h := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x / p))
  linarith

private theorem residue_add_period {p : ℝ} (hp : 0 < p) (x : ℝ) (z : ℤ) :
    ramseyResidue p (x + (z : ℝ) * p) = ramseyResidue p x := by
  have hdiv : (x + (z : ℝ) * p) / p = x / p + (z : ℝ) := by
    field_simp
  unfold ramseyResidue
  rw [hdiv, Int.floor_add_intCast, Int.cast_add]
  ring

private theorem gap_formula (p : ℝ) (m : ℕ) (u β : ℝ) :
    ramseyCircleGap p m u β =
      let xs := ((Finset.range m).image (fun k : ℕ =>
        ramseyResidue p (-u * (k : ℝ)^2 - β*k))).sort (· ≤ ·)
      ((xs.zip xs.tail).map (fun pair => pair.2-pair.1) ++
        [p + xs.headD 0 - xs.getLastD 0]).foldl max 0 := by
  classical
  unfold ramseyCircleGap
  simp only [Finset.bind_def, Finset.pure_def, Finset.sup_singleton_apply,
    Finset.image_image]
  rfl

private theorem gap_add_period {p : ℝ} (hp : 0 < p) (m : ℕ) (u β : ℝ) (n : ℤ) :
    ramseyCircleGap p m u (β + (n : ℝ) * p) = ramseyCircleGap p m u β := by
  have shift (k : ℕ) : ramseyResidue p (-u * (k : ℝ)^2 - (β + (n : ℝ) * p) * k) =
      ramseyResidue p (-u * (k : ℝ)^2 - β * k) := by
    rw [show -u * (k : ℝ)^2 - (β + (n : ℝ) * p) * k =
      (-u * (k : ℝ)^2 - β * k) + ((-n * (k : ℤ) : ℤ) : ℝ) * p by push_cast; ring]
    exact residue_add_period hp _ _
  have hImages : ((Finset.range m).image fun k : ℕ =>
      ramseyResidue p (-u * (k : ℝ)^2 - (β + (n : ℝ) * p) * k)) =
      ((Finset.range m).image fun k : ℕ => ramseyResidue p (-u * (k : ℝ)^2 - β * k)) := by
    simp only [shift]
  rw [gap_formula, gap_formula, hImages]

private theorem pair_card : ramseyTwentyOneRemainingPairs.card = 5262 := by
  decide +kernel

private theorem foldMax_le {α : Type*} [LinearOrder α] {xs : List α} {a b : α} :
    xs.foldl max a ≤ b ↔ a ≤ b ∧ ∀ x ∈ xs, x ≤ b := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.forall_mem_cons]
    tauto

private theorem sortedPair_gap {xs : List ℝ} (hs : xs.Pairwise (· ≤ ·))
    {a b : ℝ} (hab : (a, b) ∈ xs.zip xs.tail) :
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

private theorem gap_eq_residue {p : ℝ} (hp : 0 < p) (m : ℕ) (u β : ℝ) :
    ramseyCircleGap p m u β = ramseyCircleGap p m u (ramseyResidue p β) := by
  have h := gap_add_period hp m u β (-⌊β / p⌋)
  simpa only [Int.cast_neg, neg_mul, ← sub_eq_add_neg, ramseyResidue] using h.symm

private theorem residue_eq_of_integer_multiple {p x y : ℝ} (hp : 0 < p) :
    ramseyResidue p x = ramseyResidue p y ↔ ∃ z : ℤ, x = y + (z : ℝ) * p := by
  constructor
  · intro h
    refine ⟨⌊x / p⌋ - ⌊y / p⌋, ?_⟩
    rw [Int.cast_sub]
    unfold ramseyResidue at h
    linarith
  · rintro ⟨z, rfl⟩
    exact residue_add_period hp y z

private theorem residue_collision {p : ℝ} (hp : 0 < p) {i j : ℕ} (hij : i < j)
    (u β : ℝ) :
    ramseyResidue p (-u * (i : ℝ)^2 - β * i) =
      ramseyResidue p (-u * (j : ℝ)^2 - β * j) ↔
      ∃ z : ℤ, β = p * (z : ℝ) / ((j : ℝ) - i) - u * ((i : ℝ) + j) := by
  rw [residue_eq_of_integer_multiple hp]
  have hpos : 0 < (j : ℝ) - i := sub_pos.mpr (by exact_mod_cast hij)
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    apply (eq_sub_iff_add_eq.mpr ?_)
    apply (eq_div_iff (ne_of_gt hpos)).mpr
    linear_combination hz
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hEq := (eq_div_iff (ne_of_gt hpos)).mp (eq_sub_iff_add_eq.mp hz)
    linear_combination hEq

private theorem sorted_head_zero {xs : List ℝ} (hs : xs.Pairwise (· ≤ ·))
    (h0 : (0 : ℝ) ∈ xs) (hn : ∀ x ∈ xs, 0 ≤ x) : xs.headD 0 = 0 := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    change x = 0
    apply le_antisymm _ (hn _ List.mem_cons_self)
    rcases List.mem_cons.mp h0 with he | hm
    · exact he.ge
    · exact (List.pairwise_cons.mp hs).1 _ hm

private theorem gap_le_period {p : ℝ} (hp : 0 < p) (m : ℕ) (hm : 0 < m) (u β : ℝ) :
    ramseyCircleGap p m u β ≤ p := by
  classical
  let values := (Finset.range m).image (fun k : ℕ =>
    ramseyResidue p (-u*(k : ℝ)^2-β*k))
  let xs := values.sort (· ≤ ·)
  have hs : xs.Pairwise (· ≤ ·) := values.pairwise_sort _
  have h0 : (0 : ℝ) ∈ xs := by
    apply (Finset.mem_sort _).mpr
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm, by simp [ramseyResidue]⟩
  have hBounds : ∀ x ∈ xs, 0 ≤ x ∧ x < p := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp hx)
    exact ⟨residue_nonneg hp _, residue_lt hp _⟩
  have hlast : 0 ≤ xs.getLastD 0 := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (List.ne_nil_of_mem h0)]
    exact (hBounds _ (List.getLast_mem _)).1
  rw [gap_formula]
  change (((xs.zip xs.tail).map (fun pair => pair.2 - pair.1)) ++
    [p + xs.headD 0 - xs.getLastD 0]).foldl max 0 ≤ p
  apply foldMax_le.mpr
  refine ⟨hp.le, ?_⟩
  intro x hx
  rcases List.mem_append.mp hx with hm | hm
  · obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hm
    obtain ⟨ha, hb, _, _⟩ := sortedPair_gap hs hab
    exact le_trans (sub_le_self _ (hBounds _ ha).1) (hBounds _ hb).2.le
  · rw [List.mem_singleton.mp hm, sorted_head_zero hs h0 fun y hy => (hBounds y hy).1,
      add_zero]
    exact sub_le_self _ hlast

private theorem maxGap_le_period {p : ℝ} (hp : 0 < p) (m : ℕ) (hm : 0 < m)
    (u : ℝ) : ramseyMaxGap p m u ≤ p := by
  unfold ramseyMaxGap
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨β, rfl⟩
  exact gap_le_period hp m hm u β

private theorem gap_le_maxGap {p : ℝ} (hp : 0 < p) (m : ℕ) (hm : 0 < m)
    (u β : ℝ) : ramseyCircleGap p m u β ≤ ramseyMaxGap p m u := by
  unfold ramseyMaxGap
  have hb : BddAbove (Set.range (fun x : ℝ => ramseyCircleGap p m u x)) := by
    refine ⟨p, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact gap_le_period hp m hm u x
  exact le_csSup hb ⟨β, rfl⟩

private theorem gap_affine_bound {a b t a₁ a₂ B : ℝ}
    (ht : a ≤ t ∧ t ≤ b)
    (ha : a₁ + a₂ * a ≤ B) (hb : a₁ + a₂ * b ≤ B) :
    a₁ + a₂ * t ≤ B := by
  rcases le_total 0 a₂ with h | h
  · exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left ht.2 h) _) hb
  · exact le_trans (add_le_add_right (mul_le_mul_of_nonpos_left ht.1 h) _) ha

private theorem interval_integer_between {p u : ℝ} {i j : ℕ}
    (hij : i < j) (z : ℤ) :
    ∃ (w n : ℤ), 0 ≤ w ∧ w < (j : ℤ) - i ∧
      p * (z : ℝ) / ((j : ℝ) - i) - u * ((i : ℝ) + j) =
        (p * (w : ℝ) / ((j : ℝ) - i) - u * ((i : ℝ) + j)) + (n : ℝ) * p := by
  let d : ℤ := (j : ℤ) - i
  have hd : 0 < d := by
    have : (i : ℤ) < j := by exact_mod_cast hij
    omega
  have hSplit : z % d + (z / d) * d = z := by simpa only [Int.mul_comm] using Int.emod_add_mul_ediv z d
  refine ⟨z % d, z / d, Int.emod_nonneg z hd.ne', Int.emod_lt_of_pos z hd, ?_⟩
  have hReal : (z : ℝ) = (↑(z % d) : ℝ) + (↑(z / d) : ℝ) * ((j : ℝ) - i) := by
    have hEq := congrArg (fun t : ℤ => (t : ℝ)) hSplit.symm
    push_cast [d] at hEq
    exact hEq
  rw [hReal]
  have hne : (j : ℝ) - i ≠ 0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast hij))
  field_simp
  <;> ring

private theorem floor_affine_eq_on_interval {c d l r : ℝ}
    (hn : ∀ t, l < t → t < r → ∀ z : ℤ, c + d * t ≠ (z : ℝ))
    {x y : ℝ} (hx : l < x ∧ x < r) (hy : l < y ∧ y < r) :
    ⌊c + d * x⌋ = ⌊c + d * y⌋ := by
  have between {s t : ℝ} (hs : l < s ∧ s < r) (ht : l < t ∧ t < r)
      (h : ⌊c + d * s⌋ < ⌊c + d * t⌋) : False := by
    let z := ⌊c + d * t⌋
    have hUpper : c + d * s < (z : ℝ) := Int.floor_lt.mp h
    have hLower : (z : ℝ) ≤ c + d * t := Int.floor_le _
    have hStrict : (z : ℝ) < c + d * t :=
      lt_of_le_of_ne hLower (Ne.symm (hn t ht.1 ht.2 z))
    let w := ((z : ℝ) - (c + d * s)) / ((c + d * t) - (c + d * s))
    have hPos : 0 < (c + d * t) - (c + d * s) := by linarith
    have hw0 : 0 ≤ w := div_nonneg (by linarith) hPos.le
    have hw1 : w ≤ 1 := (div_le_one hPos).mpr (by linarith)
    let v := (1 - w) * s + w * t
    have htr : l < v ∧ v < r := by
      by_cases hZero : w = 0
      · simpa [v, hZero] using hs
      constructor
      · have h1 := mul_nonneg (sub_pos.mpr hs.1).le (sub_nonneg.mpr hw1)
        have h2 := mul_pos (sub_pos.mpr ht.1) (lt_of_le_of_ne hw0 (Ne.symm hZero))
        dsimp [v]
        nlinarith
      · have h1 := mul_nonneg (sub_pos.mpr hs.2).le (sub_nonneg.mpr hw1)
        have h2 := mul_pos (sub_pos.mpr ht.2) (lt_of_le_of_ne hw0 (Ne.symm hZero))
        dsimp [v]
        nlinarith
    apply hn v htr.1 htr.2 z
    have hmul : w * ((c + d * t) - (c + d * s)) = (z : ℝ) - (c + d * s) :=
      (div_mul_cancel₀ _ hPos.ne')
    dsimp [v]
    linear_combination hmul
  rcases lt_trichotomy ⌊c + d * x⌋ ⌊c + d * y⌋ with h | h | h
  · exact (between hx hy h).elim
  · exact h
  · exact (between hy hx h).elim

private theorem gap_pair_between {xs : List ℝ} {a b : ℝ}
    (hs : xs.Pairwise (· ≤ ·)) (ha : a ∈ xs) (hb : b ∈ xs) (hab : a < b)
    (hempty : ∀ x ∈ xs, ¬ (a < x ∧ x < b)) :
    (a, b) ∈ xs.zip xs.tail := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    have hcons := List.pairwise_cons.mp hs
    cases xs with
    | nil =>
      have hea : a = x := by simpa using ha
      have heb : b = x := by simpa using hb
      exact (ne_of_lt hab (hea.trans heb.symm)).elim
    | cons y ys =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]
      by_cases ham : a ∈ y :: ys
      · have hbm : b ∈ y :: ys := (List.mem_cons.mp hb).resolve_left fun h =>
          (not_lt_of_ge (h.symm ▸ hcons.1 a ham)) hab
        exact Or.inr (ih hcons.2 ham hbm (fun z hz => hempty z (List.mem_cons_of_mem x hz)))
      · have he := (List.mem_cons.mp ha).resolve_right ham
        have hya : a ≤ y := by rw [he]; exact hcons.1 y List.mem_cons_self
        have hay : a < y := lt_of_le_of_ne hya (fun e => ham (e.symm ▸ List.mem_cons_self))
        have hbm : b ∈ y :: ys := (List.mem_cons.mp hb).resolve_left (fun h => ne_of_lt hab (he.trans h.symm))
        have hyb : y ≤ b := (List.mem_cons.mp hbm).elim (fun h => h.symm.le) ((List.pairwise_cons.mp hcons.2).1 _)
        have hby : b ≤ y := le_of_not_gt fun h =>
          hempty y (List.mem_cons_of_mem _ List.mem_cons_self) ⟨hay, h⟩
        exact Or.inl (Prod.ext he (le_antisymm hby hyb))

private theorem floor_div_nat (z : ℤ) (d : ℕ) :
    ⌊(z : ℝ) / d⌋ = z / (d : ℤ) := by
  exact_mod_cast Rat.floor_intCast_div_natCast z d

private theorem residue_scaled {p d : ℕ} (hd : 0 < d) (z : ℤ) :
    ramseyResidue (p : ℝ) ((z : ℝ) / d) = (↑(z % (↑(d * p) : ℤ)) : ℝ) / d := by
  have hDiv : (z : ℝ) / d / p = (z : ℝ) / ((d * p : ℕ) : ℝ) := by
    rw [Nat.cast_mul, div_div]
  rw [ramseyResidue, hDiv, floor_div_nat]
  have hRemainder : (↑(z % (↑(d * p) : ℤ)) : ℝ) =
      (z : ℝ) - (↑(z / (↑(d * p) : ℤ)) : ℝ) * ((d * p : ℕ) : ℝ) := by
    rw [Int.emod_def]
    push_cast
    ring
  rw [hRemainder, Nat.cast_mul]
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp
  push_cast
  ring

private theorem gaps_bound_iff_empty_intervals {xs : List ℝ} {bound : ℝ}
    (hs : xs.Pairwise (· ≤ ·)) (hB : 0 ≤ bound) :
    (∀ edge ∈ xs.zip xs.tail, edge.2 - edge.1 ≤ bound) ↔
      ∀ a ∈ xs, ∀ b ∈ xs, a < b →
        (∀ c ∈ xs, ¬ (a < c ∧ c < b)) → b - a ≤ bound := by
  constructor
  · intro h a ha b hb hab he
    exact h (a, b) (gap_pair_between hs ha hb hab he)
  · intro h edge he
    rcases edge with ⟨a, b⟩
    obtain ⟨ha, hb, hab, hEmpty⟩ := sortedPair_gap hs he
    rcases lt_or_eq_of_le hab with hab | hab
    · exact h a ha b hb hab hEmpty
    · simpa [hab] using hB

private theorem sorted_affine_gap_bound {l r t bound : ℝ}
    (ht : l ≤ t ∧ t ≤ r) (coeffs : List (ℝ × ℝ))
    (hl : ∀ e ∈ coeffs.zip coeffs.tail,
      (e.2.1 + e.2.2 * l) - (e.1.1 + e.1.2 * l) ≤ bound)
    (hr : ∀ e ∈ coeffs.zip coeffs.tail,
      (e.2.1 + e.2.2 * r) - (e.1.1 + e.1.2 * r) ≤ bound) :
    ∀ e ∈ coeffs.zip coeffs.tail,
      (e.2.1 + e.2.2 * t) - (e.1.1 + e.1.2 * t) ≤ bound := by
  intro e he
  have hEq (x : ℝ) :
      (e.2.1 + e.2.2 * x) - (e.1.1 + e.1.2 * x) =
        (e.2.1 - e.1.1) + (e.2.2 - e.1.2) * x := by ring
  rw [hEq]
  apply gap_affine_bound ht
  · rw [← hEq]
    exact hl e he
  · rw [← hEq]
    exact hr e he

private def ratResidue (p x : ℚ) : ℚ := x - (⌊x / p⌋ : ℚ) * p

private def ratCircleGap (p : ℚ) (m : ℕ) (u β : ℚ) : ℚ :=
  let xs := ((Finset.range m).image fun k : ℕ => ratResidue p (-u * (k : ℚ)^2 - β*k)).sort
  ((xs.zip xs.tail).map (fun pair => pair.2 - pair.1) ++
    [p + xs.headD 0 - xs.getLastD 0]).foldl max 0

private theorem cast_ratResidue (p x : ℚ) :
    (ratResidue p x : ℝ) = ramseyResidue p x := by
  unfold ratResidue ramseyResidue
  norm_cast

private theorem cast_rat_foldl (xs : List ℚ) (a : ℚ) :
    ((xs.foldl max a : ℚ) : ℝ) = (xs.map (fun q : ℚ => (q : ℝ))).foldl max (a : ℝ) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, ih, Rat.cast_max]

private theorem cast_rat_values (p : ℚ) (m : ℕ) (u β : ℚ) :
    let emb := (Rat.castOrderEmbedding (K := ℝ)).toEmbedding
    let values := (Finset.range m).image (fun k : ℕ => ratResidue p (-u * (k : ℚ)^2 - β*k))
    values.map emb =
      (Finset.range m).image (fun k : ℕ => ramseyResidue p (-u * (k : ℝ)^2 - β*k)) := by
  change ((Finset.range m).image _).map (Rat.castOrderEmbedding (K := ℝ)).toEmbedding = _
  rw [Finset.map_eq_image, Finset.image_image]
  congr 1
  funext k
  change (ratResidue p (-u * (k : ℚ)^2 - β*k) : ℝ) = _
  rw [cast_ratResidue]
  push_cast
  <;> rfl

private def ratBreakpoint (p u : ℚ) (i j v : ℕ) : ℚ :=
  p * v / ((j : ℚ) - i) - u * ((i : ℚ) + j)

private def ratBreakpoints (p : ℚ) (m : ℕ) (u : ℚ) : Finset ℚ :=
  insert 0 <| (Finset.range m).biUnion fun j =>
    (Finset.range j).biUnion fun i =>
      (Finset.range (j - i)).image (ratBreakpoint p u i j)

private theorem affine_order_extends {a b c d l r : ℝ}
    (h : ∀ t, l < t → t < r → a + b * t ≤ c + d * t)
    (hlt : l < r) : ∀ t, l ≤ t → t ≤ r → a + b * t ≤ c + d * t := by
  have closed : IsClosed {t : ℝ | a + b * t ≤ c + d * t} := by
    apply isClosed_le <;> fun_prop
  have hSubset : Set.Ioo l r ⊆ {t : ℝ | a + b * t ≤ c + d * t} :=
    fun t ht => h t ht.1 ht.2
  have hClosure := closure_minimal hSubset closed
  rw [closure_Ioo hlt.ne] at hClosure
  exact fun t hl hr => hClosure ⟨hl, hr⟩

private theorem residue_affine_on_cell {p u : ℝ} {k : ℕ}
    {l r x : ℝ} (hx : l < x ∧ x < r)
    (hAvoid : ∀ t, l < t → t < r → ∀ z : ℤ,
      (-u * (k : ℝ)^2 - t*k) / p ≠ (z : ℝ)) :
    ∀ t, l < t → t < r →
      ramseyResidue p (-u * (k : ℝ)^2 - t*k) =
        -u * (k : ℝ)^2 - t*k - (⌊(-u * (k : ℝ)^2 - x*k) / p⌋ : ℝ) * p := by
  have hRewrite (t : ℝ) :
      (-u * (k : ℝ)^2 - t*k) / p = (-u * (k : ℝ)^2) / p + (-(k : ℝ)/p) * t := by
    ring
  intro t hl hr
  have hF := floor_affine_eq_on_interval (c := (-u * (k : ℝ)^2) / p)
    (d := -(k : ℝ) / p) (fun t hl hr z => by rw [← hRewrite]; exact hAvoid t hl hr z) ⟨hl, hr⟩ hx
  unfold ramseyResidue
  rw [hRewrite t, hRewrite x, hF]

private theorem cast_rat_head (xs : List ℚ) :
    ((xs.headD 0 : ℚ) : ℝ) = (xs.map (fun q : ℚ => (q : ℝ))).headD 0 := by
  cases xs <;> simp

private theorem cast_rat_last (xs : List ℚ) :
    ((xs.getLastD 0 : ℚ) : ℝ) = (xs.map (fun q : ℚ => (q : ℝ))).getLastD 0 := by
  by_cases hn : xs = []
  · simp [hn]
  · rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?,
      List.getLast?_eq_some_getLast hn,
      List.getLast?_eq_some_getLast (by simpa using hn)]
    simp

private theorem cast_rat_circleGap (p : ℚ) (m : ℕ) (u β : ℚ) :
    (ratCircleGap p m u β : ℝ) = ramseyCircleGap p m u β := by
  rw [gap_formula]
  unfold ratCircleGap
  let values := (Finset.range m).image (fun k : ℕ => ratResidue p (-u * (k : ℚ)^2 - β*k))
  let xs := values.sort
  have hsort : xs.map (fun q : ℚ => (q : ℝ)) =
      ((Finset.range m).image (fun k : ℕ => ramseyResidue p
        (-(u : ℝ) * (k : ℝ)^2 - (β : ℝ)*k))).sort (· ≤ ·) := by
    let emb := (Rat.castOrderEmbedding (K := ℝ)).toEmbedding
    have h₁ : xs.map emb = (values.map emb).sort :=
      Finset.map_sort emb values (· ≤ ·) (· ≤ ·) (fun a _ b _ => Rat.cast_le.symm)
    change xs.map emb = _
    rwa [cast_rat_values p m u β] at h₁
  change (↑(((xs.zip xs.tail).map (fun pair => pair.2 - pair.1) ++
    [p + xs.headD 0 - xs.getLastD 0]).foldl max 0) : ℝ) = _
  rw [cast_rat_foldl, List.map_append, Rat.cast_zero, ← hsort]
  congr 2
  · rw [← List.map_tail, List.zip_map]
    simp only [List.map_map]
    congr 1
    funext edge
    exact Rat.cast_sub _ _
  · simp only [List.map_cons, List.map_nil, Rat.cast_sub, Rat.cast_add, cast_rat_head,
      cast_rat_last]

private theorem residue_eq_of_lift {p x y : ℝ} (hp : 0 < p)
    (hy : 0 ≤ y ∧ y < p) (h : ∃ z : ℤ, x = y + (z : ℝ) * p) :
    ramseyResidue p x = y := by
  obtain ⟨z, rfl⟩ := h
  rw [residue_add_period hp, ramseyResidue]
  have hf : ⌊y / p⌋ = 0 := Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg hy.1 hp.le, (div_lt_one hp).mpr hy.2⟩
  simp [hf]

private theorem residue_boundary {p x y : ℝ} (hp : 0 < p)
    (hy : 0 ≤ y ∧ y ≤ p) (h : ∃ z : ℤ, x = y + (z : ℝ) * p) :
    y = p ∨ ramseyResidue p x = y := by
  rcases lt_or_eq_of_le hy.2 with hlt | he
  · exact Or.inr (residue_eq_of_lift hp ⟨hy.1, hlt⟩ h)
  · exact Or.inl he

private theorem zipWithLast {α : Type*} {xs : List α} (hn : xs ≠ []) (p : α) :
    (xs ++ [p]).zip (xs ++ [p]).tail =
      xs.zip xs.tail ++ [(xs.getLast hn, p)] := by
  induction xs with
  | nil => exact (hn rfl).elim
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have h := ih (by simp : y :: ys ≠ [])
      simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.getLast_cons_cons]
        at h ⊢
      exact congrArg (List.cons (x, y)) h

private theorem bound_from_same_support {xs ys : List ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hs : xs.Pairwise (· ≤ ·)) (ht : ys.Pairwise (· ≤ ·))
    (he : ∀ x, x ∈ xs ↔ x ∈ ys)
    (hx : ∀ edge ∈ xs.zip xs.tail, edge.2 - edge.1 ≤ B) :
    ∀ edge ∈ ys.zip ys.tail, edge.2 - edge.1 ≤ B := by
  apply (gaps_bound_iff_empty_intervals ht hB).mpr
  intro a ha b hb hab hEmpty
  exact (gaps_bound_iff_empty_intervals hs hB).mp hx a ((he a).mpr ha)
    b ((he b).mpr hb) hab fun c hc => hEmpty c ((he c).mp hc)

private theorem order_of_no_intersection {l r x : ℝ} {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hx : x ∈ Set.Ioo l r)
    (h : f x < g x) (hNo : ∀ t ∈ Set.Ioo l r, f t ≠ g t) :
    ∀ t ∈ Set.Icc l r, f t ≤ g t := by
  let F (t : ℝ) := f t - g t
  have hF : Continuous F := hf.sub hg
  have hxF : F x < 0 := sub_neg.mpr h
  have hInner : Set.Ioo l r ⊆ {t | f t ≤ g t} := by
    intro t ht
    change f t ≤ g t
    by_contra! hOpp
    have htF : 0 < F t := sub_pos.mpr hOpp
    rcases le_total x t with hxt | htx
    · obtain ⟨y, hy, hZero⟩ := intermediate_value_Icc hxt hF.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (F x) (F t) from ⟨hxF.le, htF.le⟩)
      exact hNo y ⟨lt_of_lt_of_le hx.1 hy.1, lt_of_le_of_lt hy.2 ht.2⟩
        (sub_eq_zero.mp hZero)
    · obtain ⟨y, hy, hZero⟩ := intermediate_value_Icc' htx hF.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (F x) (F t) from ⟨hxF.le, htF.le⟩)
      exact hNo y ⟨lt_of_lt_of_le ht.1 hy.1, lt_of_le_of_lt hy.2 hx.2⟩
        (sub_eq_zero.mp hZero)
  have hClosed : IsClosed {t | f t ≤ g t} := isClosed_le hf hg
  have hSub := closure_minimal hInner hClosed
  rwa [closure_Ioo (lt_trans hx.1 hx.2).ne] at hSub

private theorem circle_gap_bound_of_augmented {p : ℝ} {xs : List ℝ} {B : ℝ}
    (hn : xs ≠ []) (hHead : xs.headD 0 = 0) (hB : 0 ≤ B) :
    (((xs.zip xs.tail).map (fun pair => pair.2 - pair.1)) ++
      [p + xs.headD 0 - xs.getLastD 0]).foldl max 0 ≤ B ↔
    (∀ e ∈ (xs ++ [p]).zip ((xs ++ [p]).tail), e.2 - e.1 ≤ B) := by
  rw [foldMax_le, and_iff_right hB, hHead, add_zero, List.getLastD_eq_getLast?,
    List.getLast?_eq_some_getLast hn, zipWithLast hn]
  simp only [Option.getD_some, List.forall_mem_append, List.forall_mem_map,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]

private theorem affine_gap_control {l r t B : ℝ}
    (ht : t ∈ Set.Icc l r) (hB : 0 ≤ B) (coeffs : List (ℝ × ℝ))
    (left right : List ℝ)
    (hLeft : left.Pairwise (· ≤ ·)) (hRight : right.Pairwise (· ≤ ·))
    (hSLeft : (coeffs.map (fun e => e.1 + e.2*l)).Pairwise (· ≤ ·))
    (hSRight : (coeffs.map (fun e => e.1 + e.2*r)).Pairwise (· ≤ ·))
    (hsL : ∀ x, x ∈ left ↔ x ∈ coeffs.map (fun e => e.1 + e.2*l))
    (hsR : ∀ x, x ∈ right ↔ x ∈ coeffs.map (fun e => e.1 + e.2*r))
    (hL : ∀ edge ∈ left.zip left.tail, edge.2 - edge.1 ≤ B)
    (hR : ∀ edge ∈ right.zip right.tail, edge.2 - edge.1 ≤ B) :
    let mid := coeffs.map (fun e => e.1 + e.2*t)
    ∀ edge ∈ mid.zip mid.tail, edge.2 - edge.1 ≤ B := by
  let ev (x : ℝ) (e : ℝ × ℝ) := e.1 + e.2*x
  have zip_eval (x : ℝ) :
      (coeffs.map (ev x)).zip (coeffs.map (ev x)).tail =
        (coeffs.zip coeffs.tail).map (Prod.map (ev x) (ev x)) := by
    rw [← List.map_tail, List.zip_map]
  have hLen (x : ℝ) (imp : ∀ e ∈ (coeffs.map (ev x)).zip (coeffs.map (ev x)).tail,
      e.2 - e.1 ≤ B) :
      ∀ e ∈ coeffs.zip coeffs.tail, ev x e.2 - ev x e.1 ≤ B := by
    intro e he
    apply imp (Prod.map (ev x) (ev x) e)
    rw [zip_eval]
    exact List.mem_map_of_mem he
  have hAt := sorted_affine_gap_bound ht coeffs
    (hLen l (bound_from_same_support hB hLeft hSLeft hsL hL))
    (hLen r (bound_from_same_support hB hRight hSRight hsR hR))
  change ∀ e ∈ (coeffs.map (ev t)).zip (coeffs.map (ev t)).tail, e.2 - e.1 ≤ B
  rw [zip_eval]
  intro e hm
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
  exact hAt k hk

private noncomputable def augmentedValues (p : ℝ) (m : ℕ) (u β : ℝ) : List ℝ :=
  ((Finset.range m).image (fun k : ℕ => ramseyResidue p (-u*(k : ℝ)^2-β*k))).sort ++ [p]

private theorem mem_augmentedValues (p : ℝ) (m : ℕ) (u β a : ℝ) :
    a ∈ augmentedValues p m u β ↔
      a = p ∨ ∃ k : ℕ, k < m ∧ ramseyResidue p (-u*(k : ℝ)^2-β*k) = a := by
  simp only [augmentedValues, List.mem_append, Finset.mem_sort, Finset.mem_image,
    Finset.mem_range, List.mem_singleton]
  exact or_comm

private theorem augmentedValues_sorted {p : ℝ} (hp : 0 < p) (m : ℕ) (u β : ℝ) :
    (augmentedValues p m u β).Pairwise (· ≤ ·) := by
  unfold augmentedValues
  refine List.pairwise_append.mpr ⟨Finset.pairwise_sort _ _, List.pairwise_singleton _ _, ?_⟩
  intro a ha b hb
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sort _ |>.mp ha)
  rw [List.mem_singleton.mp hb]
  exact (residue_lt hp _).le

private theorem augmentedValues_bound {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 0 < m)
    (u β : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ramseyCircleGap p m u β ≤ B ↔
      ∀ e ∈ (augmentedValues p m u β).zip (augmentedValues p m u β).tail,
        e.2 - e.1 ≤ B := by
  let s := (Finset.range m).image (fun k : ℕ => ramseyResidue p (-u*(k : ℝ)^2-β*k))
  have hZero : (0 : ℝ) ∈ s.sort := by
    apply (Finset.mem_sort _).mpr
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm, by simp [ramseyResidue]⟩
  have hHead : s.sort.headD 0 = 0 := by
    apply sorted_head_zero (s.pairwise_sort _) hZero
    intro a ha
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sort _ |>.mp ha)
    exact residue_nonneg hp _
  rw [gap_formula]
  exact circle_gap_bound_of_augmented (List.ne_nil_of_mem hZero) hHead hB

private theorem residue_noncollision_zero {p u t : ℝ} (hp : 0 < p) {k : ℕ}
    (h : ramseyResidue p (-u*(k : ℝ)^2-t*k) ≠ 0) :
    ∀ z : ℤ, (-u*(k : ℝ)^2-t*k)/p ≠ (z : ℝ) := by
  intro z he
  apply h
  have hm := (div_eq_iff hp.ne').mp he
  unfold ramseyResidue
  rw [he, Int.floor_intCast, hm, sub_self]

private theorem lifted_residue_closed {p u l r : ℝ} (hp : 0 < p) (hlr : l < r)
    (k : ℕ) (z : ℤ)
    (h : ∀ t ∈ Set.Ioo l r, ramseyResidue p (-u*(k : ℝ)^2-t*k) =
      -u*(k : ℝ)^2-t*k-(z : ℝ)*p) :
    ∀ t ∈ Set.Icc l r,
      let q := -u*(k : ℝ)^2-t*k-(z : ℝ)*p
      0 ≤ q ∧ q ≤ p ∧ (q = p ∨ ramseyResidue p (-u*(k : ℝ)^2-t*k) = q) := by
  let q (t : ℝ) := -u*(k : ℝ)^2-t*k-(z : ℝ)*p
  have hCont : Continuous q := by fun_prop
  have hClosed : IsClosed {t : ℝ | q t ∈ Set.Icc (0 : ℝ) p} :=
    isClosed_Icc.preimage hCont
  have hSub : Set.Ioo l r ⊆ {t : ℝ | q t ∈ Set.Icc (0 : ℝ) p} := by
    intro t ht
    change q t ∈ Set.Icc (0 : ℝ) p
    have he : ramseyResidue p (-u*(k : ℝ)^2-t*k) = q t := h t ht
    rw [← he]
    exact ⟨residue_nonneg hp _, (residue_lt hp _).le⟩
  have hAll := closure_minimal hSub hClosed
  rw [closure_Ioo hlr.ne] at hAll
  intro t ht
  have hQ : q t ∈ Set.Icc (0 : ℝ) p := hAll ht
  exact ⟨hQ.1, hQ.2, residue_boundary hp hQ ⟨z, by ring⟩⟩

private theorem residue_at_period (p : ℝ) (hp : 0 < p) (x : ℝ) (z : ℤ)
    (h : x = p + (z : ℝ)*p) : ramseyResidue p x = 0 := by
  rw [h, residue_add_period hp, ramseyResidue, div_self hp.ne']
  simp

private theorem gap_control_on_cell {p u l r t B : ℝ} (hp : 0 < p) {m : ℕ}
    (hm : 0 < m) (ht : t ∈ Set.Ioo l r) (hB : 0 ≤ B)
    (hDistinct : ∀ x ∈ Set.Ioo l r, ∀ i < m, ∀ j < m, i ≠ j →
      ramseyResidue p (-u*(i : ℝ)^2-x*i) ≠ ramseyResidue p (-u*(j : ℝ)^2-x*j))
    (hL : ramseyCircleGap p m u l ≤ B) (hR : ramseyCircleGap p m u r ≤ B) :
    ramseyCircleGap p m u t ≤ B := by
  let point (x : ℝ) (k : ℕ) := ramseyResidue p (-u*(k : ℝ)^2-x*k)
  let z (k : ℕ) := ⌊(-u*(k : ℝ)^2-t*k)/p⌋
  let c (k : ℕ) := (-u*(k : ℝ)^2-(z k : ℝ)*p, -(k : ℝ))
  let v (x : ℝ) (k : ℕ) := (c k).1 + (c k).2*x
  have hPointZero (x : ℝ) : point x 0 = 0 := by simp [point, ramseyResidue]
  have hLift (k : ℕ) (hk : k < m) (x : ℝ) (hx : x ∈ Set.Ioo l r) :
      point x k = v x k := by
    by_cases h0 : k = 0
    · subst k
      simp [point, v, c, z, ramseyResidue]
    have avoid (y : ℝ) (hyL : l < y) (hyR : y < r) :
        ∀ q : ℤ, (-u*(k : ℝ)^2-y*k)/p ≠ (q : ℝ) := by
      apply residue_noncollision_zero hp
      change point y k ≠ 0
      rw [← hPointZero y]
      exact hDistinct y ⟨hyL, hyR⟩ k hk 0 hm h0
    have hA := residue_affine_on_cell ht avoid x hx.1 hx.2
    change point x k = _ at hA
    rw [hA]
    dsimp [v, c, z]
    ring
  let ks := (List.range m).mergeSort (fun i j => decide (point t i ≤ point t j))
  have hMem (k : ℕ) : k ∈ ks ↔ k < m :=
    (List.mergeSort_perm (List.range m) _).mem_iff.trans List.mem_range
  have hSort : ks.Pairwise (fun i j => point t i ≤ point t j) := by
    have h' := List.pairwise_mergeSort (le := fun i j => decide (point t i ≤ point t j))
      (fun _ _ _ hij hjk => by
        exact decide_eq_true (le_trans (of_decide_eq_true hij) (of_decide_eq_true hjk)))
      (fun i j => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total (point t i) (point t j)) (List.range m)
    exact h'.imp (fun h => of_decide_eq_true h)
  have hBounds (k : ℕ) (hk : k < m) (x : ℝ) (hx : x ∈ Set.Icc l r) :
      0 ≤ v x k ∧ v x k ≤ p ∧ (v x k = p ∨ point x k = v x k) := by
    have hV (y : ℝ) : v y k = -u*(k : ℝ)^2-y*k-(z k : ℝ)*p := by
      dsimp [v, c]
      ring
    rw [hV]
    apply lifted_residue_closed hp (lt_trans ht.1 ht.2) k (z k) _ x hx
    intro y hy
    exact (hLift k hk y hy).trans (hV y)
  have hSorted (x : ℝ) (hx : x ∈ Set.Icc l r) :
      (ks.map (v x) ++ [p]).Pairwise (· ≤ ·) := by
    refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr ?_,
      List.pairwise_singleton _ _, ?_⟩
    · apply List.Pairwise.imp_of_mem _ hSort
      intro i j hi hj hij
      by_cases he : i = j
      · subst j
        exact le_rfl
      have hi' := (hMem i).mp hi
      have hj' := (hMem j).mp hj
      have hStrict : v t i < v t j := by
        rw [← hLift i hi' t ht, ← hLift j hj' t ht]
        exact lt_of_le_of_ne hij (hDistinct t ht i hi' j hj' he)
      have hNo (y : ℝ) (hy : y ∈ Set.Ioo l r) : v y i ≠ v y j := by
        rw [← hLift i hi' y hy, ← hLift j hj' y hy]
        exact hDistinct y hy i hi' j hj' he
      exact order_of_no_intersection (by dsimp [v]; fun_prop) (by dsimp [v]; fun_prop)
        ht hStrict hNo x hx
    · intro a ha b hb
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
      rw [List.mem_singleton.mp hb]
      exact (hBounds k ((hMem k).mp hk) x hx).2.1
  have hSupport (x : ℝ) (hx : x ∈ Set.Icc l r) (a : ℝ) :
      a ∈ augmentedValues p m u x ↔ a ∈ ks.map (v x) ++ [p] := by
    rw [mem_augmentedValues, List.mem_append, List.mem_singleton, List.mem_map]
    constructor
    · rintro (rfl | ⟨k, hk, hkEq⟩)
      · exact Or.inr rfl
      · rcases (hBounds k hk x hx).2.2 with hAt | hAt
        · left
          refine ⟨0, (hMem 0).mpr hm, ?_⟩
          have hZeroV : v x 0 = 0 := by simp [v, c, z]
          rw [hZeroV, ← hkEq]
          symm
          apply residue_at_period p hp _ (z k)
          have he : v x k = -u*(k : ℝ)^2-x*k-(z k : ℝ)*p := by dsimp [v, c]; ring
          linarith
        · exact Or.inl ⟨k, (hMem k).mpr hk, hAt.symm.trans hkEq⟩
    · rintro (⟨k, hk, rfl⟩ | rfl)
      · rcases (hBounds k ((hMem k).mp hk) x hx).2.2 with hAt | hAt
        · exact Or.inl hAt
        · exact Or.inr ⟨k, (hMem k).mp hk, hAt⟩
      · exact Or.inl rfl
  let cf := ks.map c ++ [(p, 0)]
  have hMap (x : ℝ) : cf.map (fun e => e.1+e.2*x) = ks.map (v x) ++ [p] := by
    simp [cf, v, List.map_map, Function.comp_def]
  have hlr := lt_trans ht.1 ht.2
  have hl : l ∈ Set.Icc l r := ⟨le_rfl, hlr.le⟩
  have hr : r ∈ Set.Icc l r := ⟨hlr.le, le_rfl⟩
  have ht' : t ∈ Set.Icc l r := ⟨ht.1.le, ht.2.le⟩
  have hMid := affine_gap_control ht' hB cf (augmentedValues p m u l) (augmentedValues p m u r)
    (augmentedValues_sorted hp m u l) (augmentedValues_sorted hp m u r)
    ((hMap l).symm ▸ hSorted l hl) ((hMap r).symm ▸ hSorted r hr)
    (fun a => (hSupport l hl a).trans (by rw [hMap]))
    (fun a => (hSupport r hr a).trans (by rw [hMap]))
    ((augmentedValues_bound hp hm u l hB).mp hL)
    ((augmentedValues_bound hp hm u r hB).mp hR)
  rw [hMap] at hMid
  exact (augmentedValues_bound hp hm u t hB).mpr
    (bound_from_same_support hB (hSorted t ht') (augmentedValues_sorted hp m u t)
      (fun a => (hSupport t ht' a).symm) hMid)

private theorem finite_interval_control {p u B : ℝ} {m : ℕ} (hp : 0 < p)
    (hm : 0 < m) (hB : 0 ≤ B) (cuts : Finset ℝ)
    (h0 : 0 ∈ cuts) (hpIn : p ∈ cuts)
    (hCollision : ∀ t, 0 ≤ t → t < p → ∀ i < m, ∀ j < m, i ≠ j →
      ramseyResidue p (-u*(i : ℝ)^2-t*i) = ramseyResidue p (-u*(j : ℝ)^2-t*j) →
      t ∈ cuts)
    (hBound : ∀ t ∈ cuts, ramseyCircleGap p m u t ≤ B) :
    ramseyMaxGap p m u ≤ B := by
  classical
  unfold ramseyMaxGap
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨β, rfl⟩
  change ramseyCircleGap p m u β ≤ B
  rw [gap_eq_residue hp]
  let t := ramseyResidue p β
  have ht0 : 0 ≤ t := residue_nonneg hp _
  have htp : t < p := residue_lt hp _
  by_cases htCuts : t ∈ cuts
  · exact hBound t htCuts
  let lower := cuts.filter (fun x => x ≤ t)
  let upper := cuts.filter (fun x => t ≤ x)
  have hLo : lower.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0, ht0⟩⟩
  have hUp : upper.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hpIn, htp.le⟩⟩
  let l := lower.max' hLo
  let r := upper.min' hUp
  have hl := Finset.mem_filter.mp (Finset.max'_mem lower hLo)
  have hr := Finset.mem_filter.mp (Finset.min'_mem upper hUp)
  have hlt : l < t := lt_of_le_of_ne hl.2 (fun e => htCuts (e ▸ hl.1))
  have htr : t < r := lt_of_le_of_ne hr.2 (fun e => htCuts (e.symm ▸ hr.1))
  have hl0 : 0 ≤ l := Finset.le_max' lower _ (Finset.mem_filter.mpr ⟨h0, ht0⟩)
  have hrp : r ≤ p := Finset.min'_le upper _ (Finset.mem_filter.mpr ⟨hpIn, htp.le⟩)
  apply gap_control_on_cell hp hm ⟨hlt,htr⟩ hB _ (hBound l hl.1) (hBound r hr.1)
  intro x hx i hi j hj hne he
  have hIn := hCollision x (hl0.trans hx.1.le) (lt_of_lt_of_le hx.2 hrp) i hi j hj hne he
  rcases le_total x t with hxt | htx
  · exact (not_lt_of_ge (Finset.le_max' lower _ (Finset.mem_filter.mpr ⟨hIn, hxt⟩))) hx.1
  · exact (not_lt_of_ge (Finset.min'_le upper _ (Finset.mem_filter.mpr ⟨hIn, htx⟩))) hx.2

private def ratMaxGap (p : ℚ) (m : ℕ) (u : ℚ) : ℚ :=
  ((ratBreakpoints p m u).sort.map (ratCircleGap p m u)).foldl max 0

private theorem ratBreakpoint_mem (p u : ℚ) {m i j v : ℕ}
    (hi : i < j) (hj : j < m) (hv : v < j-i) :
    ratBreakpoint p u i j v ∈ ratBreakpoints p m u := by
  unfold ratBreakpoints
  apply Finset.mem_insert_of_mem
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj,
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
      Finset.mem_image.mpr ⟨v, Finset.mem_range.mpr hv, rfl⟩⟩⟩

private theorem mem_image_residue_cuts {p u : ℚ} (hp : 0 < (p : ℝ)) {m i j : ℕ}
    (hi : i < j) (hj : j < m) {t : ℝ} (ht : t ∈ Set.Ico 0 (p : ℝ))
    (h : ramseyResidue p (-(u : ℝ)*(i : ℝ)^2-t*i) =
      ramseyResidue p (-(u : ℝ)*(j : ℝ)^2-t*j)) :
    t ∈ (ratBreakpoints p m u).image (fun q : ℚ => ramseyResidue p (q : ℝ)) := by
  classical
  obtain ⟨z, hz⟩ := (residue_collision hp hi (u : ℝ) t).mp h
  obtain ⟨w, n, hw0, hwLt, he⟩ := interval_integer_between (p := (p : ℝ)) (u := (u : ℝ)) hi z
  have hv : w.toNat < j-i := by omega
  have hwCast : (w.toNat : ℝ) = (w : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hw0
  have hCast : (ratBreakpoint p u i j w.toNat : ℝ) =
      (p : ℝ) * (w : ℝ) / ((j : ℝ) - i) - (u : ℝ) * ((i : ℝ) + j) := by
    unfold ratBreakpoint
    push_cast
    rw [hwCast]
  refine Finset.mem_image.mpr ⟨_, ratBreakpoint_mem p u hi hj hv, ?_⟩
  rw [hCast]
  have hperiod := hz.trans he
  have hSelf : ramseyResidue p t = t := residue_eq_of_lift hp ⟨ht.1, ht.2⟩
    ⟨0, by simp⟩
  rw [hperiod, residue_add_period hp] at hSelf
  exact hSelf.trans hperiod.symm

private theorem foldMax_ge {α : Type*} [LinearOrder α] (xs : List α) (a : α) :
    a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left a x).trans (ih (max a x))

private theorem cast_rat_maxGap {p : ℚ} (hp : 0 < (p : ℝ)) {m : ℕ} (hm : 0 < m)
    (u : ℚ) : (ratMaxGap p m u : ℝ) = ramseyMaxGap p m u := by
  classical
  let cuts := insert (p : ℝ) ((ratBreakpoints p m u).image (fun q : ℚ => ramseyResidue p (q : ℝ)))
  have hNonneg : 0 ≤ (ratMaxGap p m u : ℝ) := by
    rw [← Rat.cast_zero (α := ℝ), Rat.cast_le]
    exact foldMax_ge _ 0
  have hRational {q : ℚ} (hq : q ∈ ratBreakpoints p m u) :
      ramseyCircleGap p m u q ≤ (ratMaxGap p m u : ℝ) := by
    rw [← cast_rat_circleGap]
    apply Rat.cast_le.mpr
    have he := (foldMax_le.mp (le_refl (ratMaxGap p m u))).2
    exact he _ (List.mem_map.mpr ⟨q, (Finset.mem_sort _).mpr hq, rfl⟩)
  have hZero : (0 : ℚ) ∈ ratBreakpoints p m u := Finset.mem_insert_self _ _
  refine le_antisymm ?_ (finite_interval_control hp hm hNonneg cuts ?_ (Finset.mem_insert_self _ _) ?_ ?_)
  · unfold ratMaxGap
    rw [cast_rat_foldl, Rat.cast_zero]
    refine foldMax_le.mpr ⟨?_, ?_⟩
    · apply le_trans _ (gap_le_maxGap hp m hm u 0)
      rw [gap_formula]
      exact foldMax_ge _ 0
    · intro a ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hq
      rw [cast_rat_circleGap]
      exact gap_le_maxGap hp m hm u x
  · apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨0, hZero, by simp [ramseyResidue]⟩
  · intro t ht0 htp i hi j hj heh he
    apply Finset.mem_insert_of_mem
    rcases lt_or_gt_of_ne heh with hij | hij
    · exact mem_image_residue_cuts hp hij hj ⟨ht0, htp⟩ he
    · exact mem_image_residue_cuts hp hij hi ⟨ht0, htp⟩ he.symm
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · have hEq := gap_add_period hp m (u : ℝ) 0 1
      simp only [Int.cast_one, one_mul, zero_add] at hEq
      rw [hEq]
      simpa only [Rat.cast_zero] using hRational hZero
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
      rw [← gap_eq_residue hp m (u : ℝ) (q : ℝ)]
      exact hRational hq

private def ratSamples (p : ℕ) : Finset ℕ := Finset.range (5*p)

private def ratScreenFor (p : ℕ) : Finset (ℕ × ℕ × ℚ × ℚ) :=
  ((ratSamples p).filter fun j : ℕ => ratMaxGap p 21 ((j : ℚ)/10) ≤ ((p-1)/4 : ℕ)).image
    fun j : ℕ =>
      let s := (p-1)/4
      let u := (j : ℚ)/10
      let delta := ((s : ℚ) - ratMaxGap p 21 u)/100
      (p,s,u-delta,u+delta)

private def ratScreen : Finset (ℕ × ℕ × ℚ × ℚ) :=
  (Finset.Icc 9 65).biUnion ratScreenFor

private def ratCovered (a b p s : ℕ) (lo hi : ℚ) : Prop :=
  let T := (p : ℚ)/2
  ⌈((b : ℚ)*lo-(a : ℚ)*(T-(s : ℚ)))/T⌉ ≤ ⌊((b : ℚ)*hi-(a : ℚ)*s)/T⌋

private instance (a b p s : ℕ) (lo hi : ℚ) : Decidable (ratCovered a b p s lo hi) :=
  inferInstanceAs (Decidable (_ ≤ (_ : ℤ)))

private theorem cast_coverage (a b p s : ℕ) (lo hi : ℚ) :
    ratCovered a b p s lo hi ↔ ramseyRationalCovered a b p s lo hi := by
  unfold ratCovered ramseyRationalCovered
  dsimp only
  rw [← Rat.ceil_cast (α := ℝ), ← Rat.floor_cast (α := ℝ)]
  push_cast
  rfl

private noncomputable def screenCast : (ℕ × ℕ × ℚ × ℚ) ↪ (ℕ × ℕ × ℝ × ℝ) :=
  (Function.Embedding.refl ℕ).prodMap ((Function.Embedding.refl ℕ).prodMap
    ((Rat.castOrderEmbedding (K := ℝ)).toEmbedding.prodMap
      (Rat.castOrderEmbedding (K := ℝ)).toEmbedding))

private def ratInterval (p j : ℕ) : ℕ × ℕ × ℚ × ℚ :=
  let s := (p-1)/4
  let u := (j : ℚ)/10
  let delta := ((s : ℚ) - ratMaxGap p 21 u)/100
  (p,s,u-delta,u+delta)

private noncomputable def realInterval (p j : ℕ) : ℕ × ℕ × ℝ × ℝ :=
  let s := (p-1)/4
  let u := (j : ℝ)/10
  let delta := ((s : ℝ) - ramseyMaxGap p 21 u)/100
  (p,s,u-delta,u+delta)

private theorem ratSample_cast (p j : ℕ) (hp : 0 < p) :
    screenCast (ratInterval p j) = realInterval p j := by
  have h := cast_rat_maxGap (p := (p : ℚ)) (by exact_mod_cast hp) (m := 21) (by decide) ((j : ℚ)/10)
  push_cast at h
  change (p,(p-1)/4, (↑((j : ℚ)/10 - ((((p-1)/4 : ℕ) : ℚ) - ratMaxGap p 21 ((j : ℚ)/10))/100) : ℝ),
      (↑((j : ℚ)/10 + ((((p-1)/4 : ℕ) : ℚ) - ratMaxGap p 21 ((j : ℚ)/10))/100) : ℝ)) = _
  unfold realInterval
  push_cast
  rw [h]

private theorem ratBound_iff (p j : ℕ) (hp : 0 < p) :
    ratMaxGap p 21 ((j : ℚ)/10) ≤ ((p-1)/4 : ℕ) ↔
      ramseyMaxGap p 21 ((j : ℝ)/10) ≤ ((p-1)/4 : ℕ) := by
  have h := cast_rat_maxGap (p := (p : ℚ)) (by exact_mod_cast hp) (m := 21) (by decide) ((j : ℚ)/10)
  push_cast at h
  rw [← h]
  exact Rat.cast_le_natCast.symm

private theorem mem_sample_image {α : Type*} [DecidableEq α]
    (periods : Finset ℕ) (accept : ℕ → ℕ → Prop) [∀ p j, Decidable (accept p j)]
    (form : ℕ → ℕ → α) (a : α) :
    a ∈ ((periods.sigma ratSamples).filter (fun q => accept q.1 q.2)).image
      (fun q => form q.1 q.2) ↔
      ∃ p ∈ periods, ∃ j ∈ ratSamples p, accept p j ∧ form p j = a := by
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_sigma, Sigma.exists]
  tauto

private theorem mem_real_screen (a : ℕ × ℕ × ℝ × ℝ) :
    a ∈ ramseyTwentyOneScreenIntervals ↔
      ∃ p ∈ Finset.Icc 9 65, ∃ j ∈ ratSamples p,
        ramseyMaxGap p 21 ((j : ℝ)/10) ≤ ((p-1)/4 : ℕ) ∧ realInterval p j = a := by
  classical
  apply mem_sample_image (Finset.Icc 9 65)
    (fun p j => ramseyMaxGap p 21 ((j : ℝ)/10) ≤ ((p-1)/4 : ℕ)) realInterval a

private theorem mem_rat_screen (a : ℕ × ℕ × ℚ × ℚ) :
    a ∈ ratScreen ↔
      ∃ p ∈ Finset.Icc 9 65, ∃ j ∈ ratSamples p,
        ratMaxGap p 21 ((j : ℚ)/10) ≤ ((p-1)/4 : ℕ) ∧ ratInterval p j = a := by
  simp only [ratScreen, ratScreenFor, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨p,hp,j,⟨hj,hBound⟩,he⟩
    exact ⟨p,hp,j,hj,hBound,he⟩
  · rintro ⟨p,hp,j,hj,hBound,he⟩
    exact ⟨p,hp,j,⟨hj,hBound⟩,he⟩

private theorem screen_image_from_mem (periods : Finset ℕ)
    (hp : ∀ p ∈ periods, 0 < p)
    (realS : Finset (ℕ × ℕ × ℝ × ℝ)) (ratS : Finset (ℕ × ℕ × ℚ × ℚ))
    (hReal : ∀ a, a ∈ realS ↔ ∃ p ∈ periods, ∃ j ∈ ratSamples p,
      ramseyMaxGap p 21 ((j : ℝ)/10) ≤ ((p-1)/4 : ℕ) ∧ realInterval p j = a)
    (hRat : ∀ a, a ∈ ratS ↔ ∃ p ∈ periods, ∃ j ∈ ratSamples p,
      ratMaxGap p 21 ((j : ℚ)/10) ≤ ((p-1)/4 : ℕ) ∧ ratInterval p j = a) :
    realS = ratS.map screenCast := by
  ext a
  rw [hReal, Finset.mem_map]
  constructor
  · rintro ⟨p, hp', j, hj, hb, rfl⟩
    have hPos := hp p hp'
    refine ⟨ratInterval p j, (hRat _).mpr ?_, ratSample_cast p j hPos⟩
    exact ⟨p, hp', j, hj, (ratBound_iff p j hPos).mpr hb, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨p, hp', j, hj, hb, rfl⟩ := (hRat q).mp hq
    have hPos := hp p hp'
    exact ⟨p, hp', j, hj, (ratBound_iff p j hPos).mp hb, (ratSample_cast p j hPos).symm⟩

private theorem real_screen_eq : ramseyTwentyOneScreenIntervals = ratScreen.map screenCast :=
  screen_image_from_mem (Finset.Icc 9 65)
    (fun p h => lt_of_lt_of_le (by decide : 0 < 9) (Finset.mem_Icc.mp h).1)
    ramseyTwentyOneScreenIntervals ratScreen mem_real_screen mem_rat_screen

private def rationalRemainder (s : Finset (ℕ × ℕ × ℚ × ℚ)) : Finset (ℕ × ℕ) :=
  ramseyTwentyOneRemainingPairs.filter fun q =>
    ¬ ∃ x ∈ s, ratCovered q.1 q.2 x.1 x.2.1 x.2.2.1 x.2.2.2

private theorem screen_cover_image_iff (sRat : Finset (ℕ × ℕ × ℚ × ℚ)) (a b : ℕ) :
    (∃ (p s : ℕ) (lo hi : ℝ), (p,s,lo,hi) ∈ sRat.map screenCast ∧
      ramseyRationalCovered a b p s lo hi) ↔
    (∃ x ∈ sRat, ratCovered a b x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  constructor
  · rintro ⟨p,s,lo,hi,hm,hc⟩
    obtain ⟨⟨p',s',lo',hi'⟩, hx, he⟩ := (Finset.mem_map (s := sRat) (f := screenCast)).mp hm
    change (p',s',(lo' : ℝ),(hi' : ℝ)) = (p,s,lo,hi) at he
    cases he
    exact ⟨_, hx, (cast_coverage _ _ _ _ _ _).mpr hc⟩
  · rintro ⟨⟨p,s,lo,hi⟩,hx,hc⟩
    exact ⟨p,s,lo,hi,(Finset.mem_map (s := sRat) (f := screenCast)).mpr ⟨(p,s,lo,hi),hx,rfl⟩,
      (cast_coverage _ _ _ _ _ _).mp hc⟩

private theorem screen_cover_iff (a b : ℕ) :
    (∃ (p s : ℕ) (lo hi : ℝ), (p,s,lo,hi) ∈ ramseyTwentyOneScreenIntervals ∧
      ramseyRationalCovered a b p s lo hi) ↔
    (∃ x ∈ ratScreen, ratCovered a b x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  rw [real_screen_eq]
  exact screen_cover_image_iff ratScreen a b





private def intAccept (p sample : ℕ) : Bool :=
  (cellIndices 21).all fun ⟨i,j,w⟩ =>
    decide (intGapCore p sample i j w ≤ (10 : ℤ) * ((j : ℤ)-i) * ((p-1)/4 : ℕ))

private theorem cellIndices_mem {m i j w : ℕ} :
    (i,j,w) ∈ cellIndices m ↔ j < m ∧ i < j ∧ w < j-i := by
  simp [cellIndices, List.mem_flatMap, List.mem_map, List.mem_range]

private theorem mem_intValues {p sample i j w : ℕ} {a : ℤ} :
    a ∈ intValues p sample i j w ↔
      ∃ k < 21, intResidue p sample i j w k = a := by
  rw [intValues, List.mem_insertionSort, List.mem_map]
  simp only [List.mem_range]

private theorem intValues_sorted (p sample i j w : ℕ) :
    (intValues p sample i j w).Pairwise (· ≤ ·) := by
  unfold intValues
  exact List.pairwise_insertionSort (· ≤ ·) _

private theorem residue_at_sample {p sample i j w k : ℕ} (hij : i < j) :
    let d : ℕ := 10 * (j-i)
    let u : ℚ := (sample : ℚ)/10
    ramseyResidue p (-(u : ℝ)*(k : ℝ)^2-(ratBreakpoint p u i j w : ℝ)*k) =
      (intResidue p sample i j w k : ℝ)/d := by
  dsimp only
  let b : ℤ := 10 * (p : ℤ) * w - (sample : ℤ) * ((j : ℤ)-i) * ((i : ℤ)+j)
  let value : ℤ := -(sample : ℤ)*((j : ℤ)-i)*(k : ℤ)^2-b*k
  let d := 10 * (j-i)
  have hd : 0 < d := Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hij)
  have hdR : (d : ℝ) = 10 * ((j : ℝ)-i) := by
    dsimp [d]
    push_cast [Nat.cast_sub hij.le]
    rfl
  have hne : (j : ℝ) - i ≠ 0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast hij))
  have he : -(↑((sample : ℚ)/10) : ℝ)*(k : ℝ)^2 -
      (ratBreakpoint p ((sample : ℚ)/10) i j w : ℝ)*k = (value : ℝ)/d := by
    unfold ratBreakpoint
    rw [hdR]
    dsimp [value,b]
    push_cast
    field_simp
    <;> ring
  rw [he, residue_scaled hd]
  have hdI : (d : ℤ) = 10 * ((j : ℤ)-i) := by
    dsimp [d]
    push_cast [Nat.cast_sub hij.le]
    rfl
  rw [Int.natCast_mul, hdI]
  rfl

private theorem gap_scale_iff {xs : List ℤ} {period : ℤ} (hn : xs ≠ [])
    {d B : ℝ} (hd : 0 < d) (hB : 0 ≤ B) :
    let ev (z : ℤ) := (z : ℝ)/d
    let ys := (xs ++ [period]).map ev
    (∀ e ∈ ys.zip ys.tail, e.2 - e.1 ≤ B) ↔
      (↑(((xs.zip xs.tail).map (fun e => e.2-e.1) ++
        [period-xs.getLastD 0]).foldl max 0) : ℝ) ≤ B*d := by
  dsimp only
  rw [← List.map_tail, List.zip_map, zipWithLast hn, List.getLastD_eq_getLast?,
    List.getLast?_eq_some_getLast hn, Option.getD_some]
  have edge_eq (e : ℤ × ℤ) :
      (↑e.2 : ℝ)/d - (↑e.1 : ℝ)/d ≤ B ↔ (↑(e.2-e.1) : ℝ) ≤ B*d := by
    rw [← sub_div, Int.cast_sub, div_le_iff₀ hd]
  have hFold (l : List ℤ) (b : ℤ) :
      (↑(l.foldl max b) : ℝ) = (l.map (fun z : ℤ => (z : ℝ))).foldl max (b : ℝ) := by
    induction l generalizing b with
    | nil => rfl
    | cons z l ih => simp only [List.foldl_cons, List.map_cons, ih, Int.cast_max]
  rw [hFold, Int.cast_zero, foldMax_le, and_iff_right (mul_nonneg hB hd.le)]
  simp only [List.map_append, List.forall_mem_append, List.forall_mem_map, List.map_cons,
    List.map_nil, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  simp only [Prod.map_fst, Prod.map_snd, edge_eq]
  rw [edge_eq (xs.getLast hn, period)]


private theorem gapFromList_iff {p u β d B : ℝ} (hpR : 0 < p) (hdR : 0 < d) (hB : 0 ≤ B)
    (xs : List ℤ) (z : ℤ) (residue : ℕ → ℤ)
    (hz : (z : ℝ)/d = p) (hSort : xs.Pairwise (· ≤ ·))
    (hMem : ∀ {y : ℤ}, y ∈ xs ↔ ∃ k < 21, residue k = y)
    (hSC : ∀ k : ℕ, ramseyResidue p (-u*(k : ℝ)^2-β*k) = (residue k : ℝ)/d) :
    ramseyCircleGap p 21 u β ≤ B ↔ (gapFromList xs z : ℝ) ≤ B*d := by
  let ev (x : ℤ) := (x : ℝ)/d
  let ys := (xs ++ [z]).map ev
  have hEvZ : ev z = p := hz
  have hSupport (a : ℝ) :
      a ∈ augmentedValues p 21 u β ↔ a ∈ ys := by
    rw [mem_augmentedValues]
    change _ ↔ a ∈ (xs ++ [z]).map ev
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton,
      List.mem_map, hEvZ]
    change (_ ∨ _) ↔ (∃ y ∈ xs, ev y = a) ∨ a = p
    simp only [hMem]
    constructor
    · rintro (rfl | ⟨k, hk, hEq⟩)
      · exact Or.inr rfl
      · exact Or.inl ⟨residue k, ⟨k,hk,rfl⟩, (hSC k).symm.trans hEq⟩
    · rintro (⟨_,⟨k,hk,rfl⟩,rfl⟩ | rfl)
      · exact Or.inr ⟨k,hk,hSC k⟩
      · exact Or.inl rfl
  have hSorted : ys.Pairwise (· ≤ ·) := by
    change ((xs ++ [z]).map ev).Pairwise (· ≤ ·)
    rw [List.map_append]
    refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr ?_, by simp, ?_⟩
    · apply hSort.imp
      intro a b hab
      exact div_le_div_of_nonneg_right (by exact_mod_cast hab) hdR.le
    · intro a ha b hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨k, _, rfl⟩ := hMem.mp hx
      rw [List.mem_map] at hb
      obtain ⟨y, hy, rfl⟩ := hb
      rw [List.mem_singleton.mp hy, hEvZ]
      change (residue k : ℝ)/d ≤ p
      rw [← hSC]
      exact (residue_lt hpR _).le
  have hn : xs ≠ [] := List.ne_nil_of_mem
    (hMem.mpr ⟨0, by decide, rfl⟩ :
      residue 0 ∈ xs)
  have hScaled := gap_scale_iff (period := z) hn hdR hB
  change (∀ e ∈ ys.zip ys.tail, e.2 - e.1 ≤ B) ↔ (gapFromList xs z : ℝ) ≤ B*d at hScaled
  rw [augmentedValues_bound hpR (by decide) _ _ hB, ← hScaled]
  exact ⟨bound_from_same_support hB (augmentedValues_sorted hpR 21 u β) hSorted hSupport,
    bound_from_same_support hB hSorted (augmentedValues_sorted hpR 21 u β) (fun a => (hSupport a).symm)⟩

private theorem intGap_bound_iff {p sample i j w : ℕ} (hp : 0 < p) (hij : i < j)
    {B : ℝ} (hB : 0 ≤ B) :
    let u : ℚ := (sample : ℚ)/10
    ramseyCircleGap p 21 u (ratBreakpoint p u i j w) ≤ B ↔
      (intGapCore p sample i j w : ℝ) ≤ B * (10 * ((j : ℝ)-i)) := by
  let d : ℕ := 10 * (j-i)
  let u : ℚ := (sample : ℚ)/10
  let β := ratBreakpoint p u i j w
  let xs := intValues p sample i j w
  let z : ℤ := 10 * ((j : ℤ)-i)*p
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hdR : 0 < (d : ℝ) := by exact_mod_cast Nat.mul_pos (by decide : 0 < 10) (Nat.sub_pos_of_lt hij)
  have hD : (d : ℝ) = 10 * ((j : ℝ)-i) := by
    dsimp [d]
    push_cast [Nat.cast_sub hij.le]
    rfl
  have hz : (z : ℝ)/(d : ℝ) = p := by
    dsimp [z]
    rw [hD]
    push_cast
    exact mul_div_cancel_left₀ _ (by linarith [hD.symm ▸ hdR])
  have hSC (k : ℕ) : ramseyResidue p (-(u : ℝ)*(k : ℝ)^2-(β : ℝ)*k) =
      (intResidue p sample i j w k : ℝ)/d := residue_at_sample hij
  change ramseyCircleGap p 21 u β ≤ B ↔ (gapFromList xs z : ℝ) ≤ B*(10*((j : ℝ)-i))
  rw [← hD]
  exact gapFromList_iff hpR hdR hB xs z _ hz (intValues_sorted p sample i j w)
    (fun {_} => mem_intValues) hSC




private theorem zeroGap_bound_iff {p sample : ℕ} (hp : 0 < p) {B : ℝ} (hB : 0 ≤ B) :
    let u : ℚ := (sample : ℚ)/10
    ramseyCircleGap p 21 u 0 ≤ B ↔ (zeroGap p sample : ℝ) ≤ B*10 := by
  let u : ℚ := (sample : ℚ)/10
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  change ramseyCircleGap p 21 u 0 ≤ B ↔ (zeroGap p sample : ℝ) ≤ B*10
  apply gapFromList_iff hpR (by norm_num : (0:ℝ) < 10) hB _ _ (zeroResidue p sample)
  · push_cast
    ring
  · exact List.pairwise_insertionSort (· ≤ ·) _
  · intro a
    rw [zeroValues, List.mem_insertionSort, List.mem_map]
    simp only [List.mem_range]
  · intro k
    have he : -(u : ℝ)*(k : ℝ)^2 - 0*(k : ℝ) =
      (↑(-(sample : ℤ)*(k : ℤ)^2) : ℝ)/(10 : ℕ) := by
      dsimp [u]
      push_cast
      ring
    rw [he, residue_scaled (by decide : 0 < (10 : ℕ))]
    rfl

private def intUpper (p sample num den : ℕ) : Bool :=
  decide (zeroGap p sample * (den : ℤ) ≤ (num : ℤ)*10) &&
  (cellIndices 21).all (fun ⟨i,j,w⟩ => decide
    (intGapCore p sample i j w * (den : ℤ) ≤ (num : ℤ) * (10*((j : ℤ)-i))))

private theorem intUpper_iff {p sample num den : ℕ} (hp : 0 < p) (hd : 0 < den) :
    intUpper p sample num den = true ↔ ratMaxGap p 21 ((sample : ℚ)/10) ≤ (num : ℚ)/den := by
  let u : ℚ := (sample : ℚ)/10
  let B : ℝ := (num : ℝ)/den
  have hB : 0 ≤ B := by positivity
  have hdR : 0 < (den : ℝ) := by exact_mod_cast hd
  have hR : (ratMaxGap p 21 u : ℝ) ≤ B ↔ ratMaxGap p 21 u ≤ (num : ℚ)/den := by
    have hCast : (((num : ℚ)/den : ℚ) : ℝ) = B := by simp [B]
    rw [← hCast, Rat.cast_le]
  rw [← hR]
  have hFold :
      (ratMaxGap p 21 u : ℝ) ≤ B ↔
        ∀ q ∈ ratBreakpoints p 21 u, ramseyCircleGap p 21 u q ≤ B := by
    unfold ratMaxGap
    rw [cast_rat_foldl, Rat.cast_zero, foldMax_le, and_iff_right hB]
    simp only [List.forall_mem_map, Finset.mem_sort, cast_rat_circleGap, Rat.cast_natCast]
  rw [hFold]
  have hZero : zeroGap p sample * (den : ℤ) ≤ (num : ℤ)*10 ↔
      ramseyCircleGap p 21 u 0 ≤ B := by
    have hz := zeroGap_bound_iff (sample := sample) hp hB
    dsimp only at hz
    rw [hz]
    have hEq : B*10 = ((num : ℝ)*10)/(den : ℝ) := by dsimp [B]; ring
    rw [hEq, le_div_iff₀ hdR]
    exact_mod_cast Iff.rfl
  have hPt (i j w : ℕ) (hi : i < j) :
      intGapCore p sample i j w * (den : ℤ) ≤ (num : ℤ) * (10*((j : ℤ)-i)) ↔
        ramseyCircleGap p 21 u (ratBreakpoint p u i j w) ≤ B := by
    have hz := intGap_bound_iff (sample := sample) (w := w) hp hi hB
    dsimp only at hz
    rw [hz]
    have hEq : B*(10*((j : ℝ)-i)) =
        (num : ℝ)*(10*((j : ℝ)-i))/(den : ℝ) := by dsimp [B]; ring
    rw [hEq, le_div_iff₀ hdR]
    exact_mod_cast Iff.rfl
  unfold intUpper
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨h0, hAll⟩ q hq
    unfold ratBreakpoints at hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · simpa only [Rat.cast_zero] using hZero.mp h0
    · simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hq
      obtain ⟨j, hj, i, hi, w, hw, rfl⟩ := hq
      exact (hPt i j w hi).mp (hAll (i,j,w) (cellIndices_mem.mpr ⟨hj,hi,hw⟩))
  · intro h
    refine ⟨hZero.mpr ?_, ?_⟩
    · simpa only [Rat.cast_zero] using h 0 (Finset.mem_insert_self _ _)
    · rintro ⟨i,j,w⟩ hm
      obtain ⟨hj, hi, hw⟩ := cellIndices_mem.mp hm
      exact (hPt i j w hi).mpr (h _ (ratBreakpoint_mem p u hi hj hw))

private theorem rejected_of_intGap {p sample i j w : ℕ} (hp : 0 < p)
    (hc : (i,j,w) ∈ cellIndices 21)
    (hGap : (10 : ℤ)*((j : ℤ)-i)*((p-1)/4 : ℕ) < intGapCore p sample i j w) :
    ¬ ratMaxGap p 21 ((sample : ℚ)/10) ≤ ((p-1)/4 : ℕ) := by
  obtain ⟨_,hi,_⟩ := cellIndices_mem.mp hc
  intro h
  have h' : ratMaxGap p 21 ((sample : ℚ)/10) ≤ (↑((p-1)/4 : ℕ) : ℚ)/1 := by
    simpa only [div_one] using h
  have hUpper := (intUpper_iff hp (by decide : 0 < (1 : ℕ))).2 h'
  simp only [intUpper, Bool.and_eq_true, List.all_eq_true] at hUpper
  have hBound := hUpper.2 (i,j,w) hc
  simp only [decide_eq_true_eq, Nat.cast_one, mul_one] at hBound
  exact (not_lt_of_ge (by simpa only [mul_comm] using hBound)) hGap

private theorem intGap_exact {p sample i j w : ℕ} (hp : 0 < p) (hi : i < j) :
    let u : ℚ := (sample : ℚ)/10
    ramseyCircleGap p 21 u (ratBreakpoint p u i j w) =
      (intGapCore p sample i j w : ℝ) / (10*((j : ℝ)-i)) := by
  let u : ℚ := (sample : ℚ)/10
  let a := ramseyCircleGap p 21 u (ratBreakpoint p u i j w)
  let d := 10*((j : ℝ)-i)
  let b := (intGapCore p sample i j w : ℝ)/d
  have hd : 0 < d := by
    dsimp [d]
    exact mul_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast hi))
  have ha : 0 ≤ a := by
    dsimp [a]
    rw [gap_formula]
    exact foldMax_ge _ 0
  have hb : 0 ≤ b := by
    apply div_nonneg _ hd.le
    apply Int.cast_nonneg
    unfold intGapCore
    dsimp only
    exact foldMax_ge _ 0
  have hEq {B : ℝ} (hB : 0 ≤ B) : a ≤ B ↔ b ≤ B := by
    have h := intGap_bound_iff (p := p) (sample := sample) (w := w) hp hi hB
    change a ≤ B ↔ (intGapCore p sample i j w : ℝ) ≤ B*d at h
    rw [h, div_le_iff₀ hd]
  exact le_antisymm ((hEq hb).mpr le_rfl) ((hEq ha).mp le_rfl)

private theorem intMax_cert {p sample num den i j w : ℕ} (hp : 0 < p)
    (hd : 0 < den) (hc : (i,j,w) ∈ cellIndices 21)
    (hUp : intUpper p sample num den = true)
    (hEx : intGapCore p sample i j w * (den : ℤ) = (num : ℤ)*(10*((j : ℤ)-i))) :
    ratMaxGap p 21 ((sample : ℚ)/10) = (num : ℚ)/den := by
  let u : ℚ := (sample : ℚ)/10
  have hUpper := (intUpper_iff hp hd).1 hUp
  obtain ⟨hj, hi, hw⟩ := cellIndices_mem.mp hc
  refine le_antisymm hUpper ?_
  have hpR : 0 < ((p : ℚ) : ℝ) := by exact_mod_cast hp
  have hMax := cast_rat_maxGap hpR (by decide : 0 < 21) u
  have hCutBound : ramseyCircleGap p 21 u (ratBreakpoint p u i j w) ≤
       (ratMaxGap p 21 u : ℝ) := by
    rw [hMax, Rat.cast_natCast]
    exact gap_le_maxGap (by exact_mod_cast hp) 21 (by decide) u _
  have hcEq := intGap_exact (p := p) (sample := sample) (w := w) hp hi
  dsimp only at hcEq
  rw [hcEq] at hCutBound
  have hEq : (intGapCore p sample i j w : ℝ)/(10*((j : ℝ)-i)) = (num : ℝ)/den := by
    have hsub : 0 < (j : ℝ) - i := sub_pos.mpr (by exact_mod_cast hi)
    apply (div_eq_div_iff (mul_ne_zero (by norm_num : (10 : ℝ) ≠ 0) hsub.ne')
      (by exact_mod_cast hd.ne')).mpr
    exact_mod_cast hEx
  rw [hEq] at hCutBound
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact hCutBound

private def intervalFromGap (p sample : ℕ) (gap : ℚ) : ℕ × ℕ × ℚ × ℚ :=
  let s := (p-1)/4
  let u := (sample : ℚ)/10
  let δ := ((s : ℚ)-gap)/100
  (p,s,u-δ,u+δ)

private def screenFromTable (gaps : ℕ → ℕ → Option ℚ) : Finset (ℕ × ℕ × ℚ × ℚ) :=
  (Finset.Icc 9 65).biUnion fun p =>
    ((ratSamples p).filter fun sample => (gaps p sample).isSome).image
      (fun sample => intervalFromGap p sample ((gaps p sample).getD 0))

private theorem screenFromTable_eq
    (gaps : ℕ → ℕ → Option ℚ)
    (hCheck : ∀ p ∈ Finset.Icc 9 65, ∀ sample ∈ ratSamples p,
      match gaps p sample with
      | none => ¬ ratMaxGap p 21 ((sample : ℚ)/10) ≤ ((p-1)/4 : ℕ)
      | some value => ratMaxGap p 21 ((sample : ℚ)/10) = value ∧ value ≤ ((p-1)/4 : ℕ)) :
    ratScreen = screenFromTable gaps := by
  classical
  unfold ratScreen screenFromTable
  apply Finset.biUnion_congr rfl
  intro p hp
  unfold ratScreenFor
  have hFilter : ((ratSamples p).filter fun sample : ℕ =>
      ratMaxGap p 21 ((sample : ℚ)/10) ≤ ((p-1)/4 : ℕ)) =
      (ratSamples p).filter (fun sample => (gaps p sample).isSome) := by
    ext sample
    simp only [Finset.mem_filter]
    by_cases hs : sample ∈ ratSamples p
    · have h := hCheck p hp sample hs
      cases hg : gaps p sample with
      | none => simp_all
      | some value => simp_all
    · simp [hs]
  rw [hFilter]
  apply Finset.image_congr
  intro sample hs
  have h := hCheck p hp sample (Finset.mem_filter.mp hs).1
  have hi := (Finset.mem_filter.mp hs).2
  cases hg : gaps p sample with
  | none => simp [hg] at hi
  | some value =>
    simp only [hg] at h
    simp [intervalFromGap, hg, h.1]

private theorem finiteVerification_of_screen
    (S : Finset (ℕ × ℕ × ℚ × ℚ))
    (hScreen : ratScreen = S)
    (hPairs : ramseyTwentyOneRemainingPairs.card = 5262)
    (hIntervals : S.card = 728)
    (hRemaining : rationalRemainder S = {(1,4),(1,8),(1,9),(1,10),(2,11),(2,15),(2,23),(3,4)}) :
    wishpool_target_prop := by
  classical
  refine ⟨hPairs, ?_, ?_⟩
  · rw [real_screen_eq, Finset.card_map, hScreen]
    exact hIntervals
  · have hRem : (ramseyTwentyOneRemainingPairs.filter fun q =>
        ¬ ∃ (p s : ℕ) (lo hi : ℝ), (p,s,lo,hi) ∈ ramseyTwentyOneScreenIntervals ∧
          ramseyRationalCovered q.1 q.2 p s lo hi) = rationalRemainder ratScreen := by
      unfold rationalRemainder
      ext q
      simp only [Finset.mem_filter, screen_cover_iff]
    rw [hRem, hScreen]
    exact hRemaining

private def intervalCovers (q : ℕ × ℕ) (interval : ℕ × ℕ × ℚ × ℚ) : Prop :=
  ratCovered q.1 q.2 interval.1 interval.2.1 interval.2.2.1 interval.2.2.2

private instance (q : ℕ × ℕ) (interval : ℕ × ℕ × ℚ × ℚ) :
    Decidable (intervalCovers q interval) :=
  inferInstanceAs (Decidable (ratCovered q.1 q.2 interval.1 interval.2.1 interval.2.2.1 interval.2.2.2))

private theorem rationalRemainder_of_witnesses
    (intervals : List (ℕ × ℕ × ℚ × ℚ)) (exceptions : Finset (ℕ × ℕ))
    (hException : exceptions ⊆ ramseyTwentyOneRemainingPairs)
    (hUncovered : ∀ q ∈ exceptions, ∀ interval ∈ intervals, ¬ intervalCovers q interval)
    (hCovered : ∀ q ∈ ramseyTwentyOneRemainingPairs, q ∉ exceptions →
      ∃ index : ℕ, ∃ hIndex : index < intervals.length,
        intervalCovers q intervals[index]) :
    rationalRemainder intervals.toFinset = exceptions := by
  classical
  ext q
  change (q ∈ ramseyTwentyOneRemainingPairs.filter
      (fun q => ¬ ∃ interval ∈ intervals.toFinset, intervalCovers q interval)) ↔ q ∈ exceptions
  simp only [Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨hPair,hNot⟩
    by_contra hException'
    obtain ⟨index,hIndex,hCover⟩ := hCovered q hPair hException'
    exact hNot ⟨intervals[index],List.getElem_mem hIndex,hCover⟩
  · intro hq
    refine ⟨hException hq, ?_⟩
    rintro ⟨interval,hInterval,hCover⟩
    exact hUncovered q hq interval hInterval hCover



private theorem integralIntervalCovers_iff (a b p s den : ℕ) (lo hi : ℤ)
    (hp : p ≠ 0) (hd : den ≠ 0) :
    integralIntervalCovers a b p s den lo hi ↔
      ratCovered a b p s ((lo : ℚ)/den) ((hi : ℚ)/den) := by
  unfold integralIntervalCovers ratCovered
  dsimp only
  rw [← Rat.ceil_intCast_div_natCast, ← Rat.floor_intCast_div_natCast]
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have hd' : (den : ℚ) ≠ 0 := by exact_mod_cast hd
  push_cast
  congr 1 <;> congr 1 <;> field_simp <;> ring


private theorem natResidue_eq {p sample i j w k : ℕ}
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


private theorem natValues_eq {p sample i j w : ℕ}
    (hp : 9 ≤ p) (hij : i ≤ j) (hw : w ≤ j-i) :
    (natValues p sample i j w).map (fun x : ℕ => (x : ℤ)) =
      intValues p sample i j w := by
  unfold natValues intValues
  rw [List.map_insertionSort (r := fun a b : ℕ => a ≤ b)
    (s := fun a b : ℤ => a ≤ b) (fun x : ℕ => (x : ℤ))]
  · rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro k hk
    have hl : k < 21 := List.mem_range.mp hk
    exact natResidue_eq hij hw (by omega)
  · intro a _ b _
    exact Int.ofNat_le.symm






private theorem coverageRow_witness {intervals : Array CoverageInterval}
    {exceptions : List (ℕ × ℕ)} {a b : ℕ} {codes : String}
    (hValid : coverageRowValid intervals exceptions a codes = true)
    (hb : 1 ≤ b) (hb' : b ≤ 524) (hCoprime : a.Coprime b)
    (hSum : 175*a+11*b < 5775) (hException : (a,b) ∉ exceptions)
    (hPos : ∀ v ∈ intervals.toList, v.period ≠ 0 ∧ v.denominator ≠ 0) :
    ∃ index : ℕ, ∃ hIndex : index < (intervals.toList.map CoverageInterval.rational).length,
       intervalCovers (a,b) (intervals.toList.map CoverageInterval.rational)[index] := by
  simp only [coverageRowValid, Bool.and_eq_true, decide_eq_true_eq] at hValid
  have hLength : codes.toList.length = 524 := hValid.2
  have hChar : b-1 < codes.toList.length := by omega
  let code := codes.toList[b-1]
  have hMember : (code,b) ∈ codes.toList.zipIdx 1 := by
    apply List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr
    exact ⟨hb,List.getElem?_eq_getElem hChar⟩
  have hDecision := List.all_eq_true.mp hValid.1 (code,b) hMember
  have hAny : (intervals[coverageIndex code]?).any (fun v => v.covers a b) = true := by
    simpa [hCoprime,hSum,hException] using hDecision
  obtain ⟨v,hv,hCover⟩ := (Option.any_eq_true _ _).mp hAny
  obtain ⟨hi,hEq⟩ := getElem?_eq_some_iff.mp hv
  have hIn : v ∈ intervals.toList := hEq ▸ Array.getElem_mem_toList hi
  have hParams := hPos v hIn
  refine ⟨coverageIndex code, by simpa using hi, ?_⟩
  rw [List.getElem_map, Array.getElem_toList, hEq]
  exact (integralIntervalCovers_iff a b v.period v.redWidth v.denominator v.lower v.upper
    hParams.1 hParams.2).mp (of_decide_eq_true hCover)


private theorem natGapBound_iff (period bound first prev : ℕ) (tail : List ℕ) :
    natGapBound period bound first prev tail = true ↔
      (∀ e ∈ (prev::tail).zip tail, (e.2 : ℤ)-(e.1 : ℤ) ≤ bound) ∧
      (period : ℤ)+first-((prev::tail).getLastD 0 : ℕ) ≤ bound := by
  induction tail generalizing prev with
  | nil =>
    have he : period+first ≤ bound+prev ↔
        (period : ℤ)+first-prev ≤ bound := by omega
    simpa [natGapBound] using he
  | cons next tail ih =>
    rw [natGapBound, Bool.and_eq_true, decide_eq_true_eq, ih]
    simp only [List.zip_cons_cons, List.forall_mem_cons, List.getLastD_cons]
    have he : next ≤ bound+prev ↔ (next : ℤ)-prev ≤ bound := by omega
    rw [he, and_assoc]

private theorem natGapBound_int (period bound : ℕ) (first : ℕ) (tail : List ℕ) :
    natGapBound period bound 0 first tail = true ↔
      gapFromList ((first::tail).map (fun x : ℕ => (x : ℤ))) period ≤ bound := by
  rw [natGapBound_iff]
  unfold gapFromList
  rw [foldMax_le, and_iff_right (Int.natCast_nonneg _)]
  simp only [List.map_cons, List.tail_cons, List.forall_mem_append,
    List.forall_mem_map, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, Nat.cast_zero, zero_add]
  rw [← List.map_cons (f := fun x : ℕ => (x : ℤ)), List.zip_map]
  have hLast :
      ((first::tail).map (fun x : ℕ => (x : ℤ))).getLastD (0 : ℤ) =
        (((first::tail).getLastD 0 : ℕ) : ℤ) := List.getLastD_map
  simp only [List.forall_mem_map, Prod.map_fst, Prod.map_snd, add_zero, hLast]


private theorem natCellBound_iff {p sample i j w bound : ℕ}
    (hp : 9 ≤ p) (hij : i ≤ j) (hw : w ≤ j-i) :
    natCellBound p sample i j w bound = true ↔
      intGapCore p sample i j w ≤ bound := by
  have hValues := natValues_eq (sample := sample) hp hij hw
  have hCount : (natValues p sample i j w).length = 21 := by
    simp [natValues, List.length_insertionSort]
  have hPeriod : ((10*(j-i)*p : ℕ):ℤ) = 10*((j : ℤ)-i)*p := by
    push_cast [Nat.cast_sub hij]
    rfl
  change _ ↔ gapFromList (intValues p sample i j w) (10*((j : ℤ)-i)*p) ≤ bound
  rw [← hValues, ← hPeriod]
  cases he : natValues p sample i j w with
  | nil => simp [he] at hCount
  | cons first tail =>
    simpa only [natCellBound, he] using natGapBound_int (10*(j-i)*p) bound first tail

private def natUpper (p sample num den : ℕ) : Bool :=
  decide (zeroGap p sample * (den : ℤ) ≤ (num : ℤ)*10) &&
    (cellIndices 21).all fun (i,j,w) => natCellBound p sample i j w (num*(10*(j-i))/den)

private theorem natUpper_iff {p sample num den : ℕ} (hp : 9 ≤ p) (hd : 0 < den) :
    natUpper p sample num den = true ↔ intUpper p sample num den = true := by
  unfold natUpper intUpper
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  apply and_congr_right
  intro _
  apply forall_congr'
  rintro ⟨i,j,w⟩
  apply imp_congr_right
  intro hm
  obtain ⟨_,hij,hw⟩ := cellIndices_mem.mp hm
  rw [natCellBound_iff hp hij.le hw.le, Int.natCast_ediv]
  rw [Int.le_ediv_iff_mul_le (by exact_mod_cast hd : (0:ℤ) < den)]
  push_cast [Nat.cast_sub hij.le]
  rfl


private theorem coverBits_aux (bound i start : ℕ) (xs : List ℕ) :
    (xs.foldl (fun bits x => bits ||| (((1 <<< bound)-1) <<< x)) start).testBit i = true ↔
      start.testBit i = true ∨ ∃ x ∈ xs, x ≤ i ∧ i < x+bound := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    rw [show (1 : ℕ) <<< bound = 2^bound by simp [Nat.shiftLeft_eq]]
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    constructor
    · rintro ((hs | ⟨hx, hd⟩) | hw)
      · exact Or.inl hs
      · exact Or.inr ⟨x, List.mem_cons_self, hx, by omega⟩
      · obtain ⟨y, hy, hyi, hd⟩ := hw
        exact Or.inr ⟨y, List.mem_cons_of_mem x hy, hyi, hd⟩
    · rintro (hs | ⟨y, hy, hyi, hd⟩)
      · exact Or.inl (Or.inl hs)
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact Or.inl (Or.inr ⟨hyi, by omega⟩)
        · exact Or.inr ⟨y, hy, hyi, hd⟩

private theorem coverBits_hit (bound i : ℕ) (xs : List ℕ)
    (h : (coverBits bound xs).testBit i = true) :
    ∃ x ∈ xs, x ≤ i ∧ i < x+bound := by
  unfold coverBits at h
  simpa using (coverBits_aux bound i 0 xs).mp h


private theorem bitsCover_sound {circumference bound : ℕ} {xs : List ℕ}
    (h : bitsCover circumference bound xs = true)
    (hRange : ∀ r ∈ xs, r < circumference) {i : ℕ} (hi : i < circumference)
    (hb : bound ≤ i) :
    ∃ r ∈ xs, r ≤ i ∧ i < r+bound := by
  let bits := coverBits bound xs
  have he : (bits ||| (bits >>> circumference)) % (2^circumference) = 2^circumference-1 := by
    simpa [bitsCover, bits, Nat.shiftLeft_eq] using h
  have bitEq := congrArg (fun b : ℕ => b.testBit i) he
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, decide_eq_true hi,
    Bool.true_and, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true] at bitEq
  rcases bitEq with hHere | hWrap
  · exact coverBits_hit _ _ _ hHere
  · obtain ⟨r, hr, _, hClose⟩ := coverBits_hit _ _ _ hWrap
    have hr' := hRange r hr
    omega

private theorem natGapBound_of_hits {period bound first : ℕ} {tail : List ℕ}
    (hSorted : (first::tail).Pairwise (· ≤ ·))
    (hRange : ∀ x ∈ first::tail, x < period)
    (hHits : ∀ i, first ≤ i → bound ≤ i → i < period →
      ∃ x ∈ first::tail, x ≤ i ∧ i < x+bound) :
    natGapBound period bound 0 first tail = true := by
  induction tail generalizing first with
  | nil =>
    simp only [natGapBound, Nat.add_zero, decide_eq_true_eq]
    by_contra! h
    obtain ⟨x,hx,_,hClose⟩ := hHits (first+bound) (by omega) (by omega) (by omega)
    have he : x = first := by simpa using hx
    omega
  | cons next rest ih =>
    have hPair := List.pairwise_cons.mp hSorted
    have hNext : next ≤ bound+first := by
      by_contra! h
      have hEdge : next < period := hRange next (by simp)
      obtain ⟨x,hx,hx0,hClose⟩ := hHits (first+bound) (by omega) (by omega) (by omega)
      rcases List.mem_cons.mp hx with he | he
      · omega
      · have hLe : next ≤ x := by
          rcases List.mem_cons.mp he with he' | hIn
          · simp [he']
          · exact (List.pairwise_cons.mp hPair.2).1 _ hIn
        omega
    simp only [natGapBound, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hNext, ih hPair.2 (fun x hx => hRange x (List.mem_cons_of_mem _ hx)) ?_⟩
    intro i hni hbi hip
    have hf : first ≤ next := hPair.1 _ (by simp)
    obtain ⟨x,hx,hxi,hClose⟩ := hHits i (hf.trans hni) hbi hip
    rcases List.mem_cons.mp hx with he | hIn
    · exact ⟨next, by simp, hni, by omega⟩
    · exact ⟨x,hIn,hxi,hClose⟩


private theorem bitsCellBound_sound {p sample i j w bound : ℕ}
    (hp : 9 ≤ p) (hij : i < j) (hw : w ≤ j-i)
    (h : bitsCellBound p sample i j w bound = true) :
    intGapCore p sample i j w ≤ bound := by
  let raw := (List.range 21).map (natResidue p sample i j w)
  let period := 10*(j-i)*p
  have hP : 0 < period :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hij)) (by omega)
  have hRawRange (x : ℕ) (hx : x ∈ raw) : x < period := by
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
    exact Nat.mod_lt _ hP
  change bitsCover period bound raw = true at h
  apply (natCellBound_iff hp hij.le hw).mp
  have hCount : (natValues p sample i j w).length = 21 := by
    simp [natValues, List.length_insertionSort]
  have hSort : (natValues p sample i j w).Pairwise (· ≤ ·) :=
    List.pairwise_insertionSort (· ≤ ·) _
  have hMem (x : ℕ) : x ∈ natValues p sample i j w ↔ x ∈ raw :=
    List.mem_insertionSort _
  cases he : natValues p sample i j w with
  | nil => simp [he] at hCount
  | cons first tail =>
    simp only [natCellBound, he]
    have hSorted : (first::tail).Pairwise (· ≤ ·) := he ▸ hSort
    have hMem' (x : ℕ) : x ∈ first::tail ↔ x ∈ raw := he ▸ hMem x
    apply natGapBound_of_hits (period := period) (bound := bound) hSorted
      (fun x hx => hRawRange x ((hMem' x).mp hx))
    intro i _ hbi hip
    obtain ⟨x,hx,hxi,hClose⟩ := bitsCover_sound h hRawRange hip hbi
    exact ⟨x,(hMem' x).mpr hx,hxi,hClose⟩


private theorem bitsUpper_sound {p sample num den : ℕ} (hp : 9 ≤ p) (hd : 0 < den)
    (h : bitsUpper p sample num den = true) : intUpper p sample num den = true := by
  unfold bitsUpper at h
  unfold intUpper
  have hParts : (decide (zeroGap p sample * (den : ℤ) ≤ (num : ℤ)*10) = true) ∧
      ((cellIndices 21).all fun (i,j,w) =>
        bitsCellBound p sample i j w (num*(10*(j-i))/den)) = true := by
    simpa only [Bool.and_eq_true] using h
  obtain ⟨hZero,hCells⟩ := hParts
  simp only [Bool.and_eq_true]
  refine ⟨hZero, List.all_eq_true.mpr ?_⟩
  rintro ⟨i,j,w⟩ hm
  obtain ⟨_,hij,hw⟩ := cellIndices_mem.mp hm
  have hBit : bitsCellBound p sample i j w (num*(10*(j-i))/den) = true :=
    List.all_eq_true.mp hCells (i,j,w) hm
  have hGap := bitsCellBound_sound (p := p) (sample := sample) (i := i) (j := j)
    (w := w) (bound := num*(10*(j-i))/den) hp hij hw.le hBit
  rw [Int.natCast_ediv, Int.le_ediv_iff_mul_le (by exact_mod_cast hd : (0:ℤ) < den)] at hGap
  apply decide_eq_true
  push_cast [Nat.cast_sub hij.le] at hGap
  exact hGap




private theorem GapCertificate.sound {p sample : ℕ} (hp : 9 ≤ p) (cert : GapCertificate)
    (hv : cert.valid p sample = true) :
    match cert.gap with
      | none => ¬ ratMaxGap p 21 ((sample : ℚ)/10) ≤ ((p-1)/4 : ℕ)
      | some value => ratMaxGap p 21 ((sample : ℚ)/10) = value ∧ value ≤ ((p-1)/4 : ℕ) := by
  have hp' : 0 < p := by omega
  cases cert with
  | accepted num den i j w =>
    simp only [GapCertificate.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨hd,hj,hi,hw,hBound⟩,hExact⟩,hUpper⟩ := hv
    change _ = (num : ℚ)/den ∧ (num : ℚ)/den ≤ _
    refine ⟨intMax_cert hp' hd (cellIndices_mem.mpr ⟨hj,hi,hw⟩)
      (bitsUpper_sound hp hd hUpper) hExact, ?_⟩
    apply (div_le_iff₀ (by exact_mod_cast hd : (0:ℚ) < den)).mpr
    exact_mod_cast hBound
  | rejected i j w =>
    simp only [GapCertificate.valid, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hv
    obtain ⟨⟨hj,hi,hw⟩,hFalse⟩ := hv
    have hNo : ¬ intGapCore p sample i j w ≤ ↑(10*(j-i)*((p-1)/4)) := by
      intro h
      have hYes : natCellBound p sample i j w (10*(j-i)*((p-1)/4)) = true :=
        (natCellBound_iff hp hi.le hw.le).mpr h
      exact Bool.noConfusion (hFalse.symm.trans hYes)
    have hGt := lt_of_not_ge hNo
    push_cast [Nat.cast_sub hi.le] at hGt
    exact rejected_of_intGap hp' (cellIndices_mem.mpr ⟨hj,hi,hw⟩) hGt


private theorem ramsey_residue_scale (s p x : ℝ) (hs : 0 < s) :
    ramseyResidue (s*p) (s*x) = s*ramseyResidue p x := by
  have h : (s*x)/(s*p) = x/p := mul_div_mul_left x p hs.ne'
  unfold ramseyResidue
  rw [h]
  ring

private theorem ramsey_fold_max_scale (s : ℝ) (hs : 0 ≤ s)
    (xs : List ℝ) (a : ℝ) :
    (xs.map (s*·)).foldl max (s*a) = s * xs.foldl max a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons, ← mul_max_of_nonneg _ _ hs, ih]

private theorem ramsey_circle_scale (s p : ℝ) (m : ℕ) (u β : ℝ) (hs : 0 < s) :
    ramseyCircleGap (s*p) m (s*u) (s*β) = s*ramseyCircleGap p m u β := by
  classical
  let f : ℝ ↪ ℝ := ⟨(s*·), (strictMono_mul_left_of_pos hs).injective⟩
  let values := (Finset.range m).image (fun k : ℕ => ramseyResidue p (-u * (k : ℝ)^2 - β*k))
  let ys := (Finset.range m).image (fun k : ℕ => ramseyResidue (s*p) (-(s*u) * (k : ℝ)^2 -(s*β)*k))
  have hValues : ys = values.map f := by
    rw [Finset.map_eq_image, show values = _ from rfl, Finset.image_image]
    dsimp [ys]
    congr 1
    funext k
    change ramseyResidue (s*p) _ = s*ramseyResidue p _
    rw [show -(s*u)*(k : ℝ)^2-(s*β)*k = s*(-u*(k:ℝ)^2-β*k) by ring,
      ramsey_residue_scale s p _ hs]
  have hSort : values.sort.map f = (values.map f).sort :=
    StrictMonoOn.map_finsetSort f values ((strictMono_mul_left_of_pos hs).strictMonoOn (↑values : Set ℝ))
  unfold ramseyCircleGap
  simp only [Finset.bind_def, Finset.pure_def, Finset.sup_singleton_apply, Finset.image_image]
  change (((ys.sort.zip ys.sort.tail).map fun e => e.2-e.1) ++
      [s*p+ys.sort.headD 0-ys.sort.getLastD 0]).foldl max 0 =
    s * ((((values.sort.zip values.sort.tail).map fun e => e.2-e.1) ++
      [p+(values.sort (· ≤ ·)).headD 0-(values.sort (· ≤ ·)).getLastD 0]).foldl max 0)
  rw [hValues, ← hSort]
  have hTail : (values.sort.map f).tail = values.sort.tail.map f := List.map_tail.symm
  rw [hTail, List.zip_map, List.map_map]
  have hHead : (values.sort.map f).headD 0 = s*((values.sort (· ≤ ·)).headD 0) := by
    cases values.sort <;> simp [f]
  have hLast : (values.sort.map f).getLastD 0 = s*((values.sort (· ≤ ·)).getLastD 0) := by
    simp only [List.getLastD_eq_getLast?, List.getLast?_map]
    cases values.sort.getLast? <;> simp [f]
  rw [hHead, hLast]
  have hWrap : s*p+s*(values.sort (· ≤ ·)).headD 0-s*(values.sort (· ≤ ·)).getLastD 0 =
    s*(p+(values.sort (· ≤ ·)).headD 0-(values.sort (· ≤ ·)).getLastD 0) := by ring
  rw [hWrap]
  have hEdge : (fun e : ℝ × ℝ => e.2-e.1) ∘ Prod.map f f =
      (s*·) ∘ (fun e : ℝ × ℝ => e.2-e.1) := by
    funext e
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, f, Function.Embedding.coeFn_mk]
    ring
  rw [hEdge, ← List.map_map]
  rw [show ([s * (p+(values.sort (· ≤ ·)).headD 0-(values.sort (· ≤ ·)).getLastD 0)] : List ℝ) =
    [p+(values.sort (· ≤ ·)).headD 0-(values.sort (· ≤ ·)).getLastD 0].map (s*·) by rfl, ← List.map_append]
  rw [show (0 : ℝ) = s*0 by simp, ramsey_fold_max_scale s hs.le]
  simp

private theorem ramsey_max_scale (s p : ℝ) (m : ℕ) (u : ℝ) (hs : 0 < s)
    (hb : BddAbove (Set.range (ramseyCircleGap p m u))) :
    ramseyMaxGap (s*p) m (s*u) = s*ramseyMaxGap p m u := by
  let e := OrderIso.mulLeft₀ s hs
  have hRange : Set.range (ramseyCircleGap (s*p) m (s*u)) =
      e '' Set.range (ramseyCircleGap p m u) := by
    ext y
    constructor
    · rintro ⟨β, rfl⟩
      refine ⟨ramseyCircleGap p m u (β/s), ⟨β/s,rfl⟩, ?_⟩
      change s*ramseyCircleGap p m u (β/s) = ramseyCircleGap (s*p) m (s*u) β
      rw [← ramsey_circle_scale s p m u (β/s) hs, show s*(β/s) = β by field_simp]
    · rintro ⟨_, ⟨β, rfl⟩, rfl⟩
      exact ⟨s*β, ramsey_circle_scale s p m u β hs⟩
  unfold ramseyMaxGap
  rw [hRange]
  exact (e.map_csSup' (Set.range_nonempty _) hb).symm

private theorem reflect_augmented_forward {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 0 < m)
    {u β a : ℝ} (ha : a ∈ augmentedValues p m u β) :
    p-a ∈ augmentedValues p m (p/2-u) (-p/2-β) := by
  rw [mem_augmentedValues] at ha ⊢
  rcases ha with rfl | ⟨k,hk,ha⟩
  · right
    exact ⟨0, hm, by simp [ramseyResidue]⟩
  · let x := -u*(k : ℝ)^2-β*k
    let y := -(p/2-u)*(k : ℝ)^2-(-p/2-β)*k
    change ramseyResidue p x = a at ha
    obtain ⟨j,hj⟩ := Int.even_mul_pred_self (k : ℤ)
    have hj' : (k : ℝ)*((k : ℝ)-1) = (j : ℝ)+(j : ℝ) := by exact_mod_cast hj
    have hxy : x+y = -(j : ℝ)*p := by
      dsimp [x,y]
      linear_combination -(p/2)*hj'
    have hb : 0 ≤ p-a ∧ p-a ≤ p := by
      have h₁ := residue_nonneg hp x
      have h₂ := residue_lt hp x
      rw [ha] at h₁ h₂
      constructor <;> linarith
    have hLift : ∃ z : ℤ, y = p-a + (z : ℝ)*p := by
      refine ⟨-j-⌊x/p⌋-1, ?_⟩
      push_cast
      unfold ramseyResidue at ha
      linear_combination hxy - ha
    rcases residue_boundary hp hb hLift with h | h
    · exact Or.inl h
    · exact Or.inr ⟨k,hk,h⟩

private theorem reflect_augmented_iff {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 0 < m)
    (u β a : ℝ) :
    p-a ∈ augmentedValues p m (p/2-u) (-p/2-β) ↔ a ∈ augmentedValues p m u β := by
  refine ⟨?_, reflect_augmented_forward hp hm⟩
  intro h
  have hr := reflect_augmented_forward hp hm h
  convert hr using 2 <;> ring

private theorem circle_reflect_bound {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 0 < m)
    {u β B : ℝ} (hB : 0 ≤ B) (h : ramseyCircleGap p m u β ≤ B) :
    ramseyCircleGap p m (p/2-u) (-p/2-β) ≤ B := by
  rw [augmentedValues_bound hp hm _ _ hB,
    gaps_bound_iff_empty_intervals (augmentedValues_sorted hp m _ _) hB]
  intro a ha b hb hab hEmpty
  have h₁ : p-b ∈ augmentedValues p m u β := by
    have hr := reflect_augmented_forward hp hm hb
    convert hr using 2 <;> ring
  have h₂ : p-a ∈ augmentedValues p m u β := by
    have hr := reflect_augmented_forward hp hm ha
    convert hr using 2 <;> ring
  have h₃ : p-b < p-a := by linarith
  have hGap := (gaps_bound_iff_empty_intervals (augmentedValues_sorted hp m u β) hB).mp
    ((augmentedValues_bound hp hm u β hB).mp h) (p-b) h₁ (p-a) h₂ h₃
    (fun c hc hBetween => hEmpty (p-c) (reflect_augmented_forward hp hm hc)
      ⟨by linarith [hBetween.2], by linarith [hBetween.1]⟩)
  linarith

private theorem max_reflect_le {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 0 < m) (u : ℝ) :
    ramseyMaxGap p m (p/2-u) ≤ ramseyMaxGap p m u := by
  have hB : 0 ≤ ramseyMaxGap p m u := by
    apply le_trans _ (gap_le_maxGap hp m hm u 0)
    rw [gap_formula]
    exact foldMax_ge _ 0
  unfold ramseyMaxGap at ⊢
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨β,rfl⟩
  have h := circle_reflect_bound hp hm hB (gap_le_maxGap hp m hm u (-p/2-β))
  rwa [show -p/2-(-p/2-β) = β by ring] at h

private theorem max_reflect_eq {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 0 < m) (u : ℝ) :
    ramseyMaxGap p m (p/2-u) = ramseyMaxGap p m u := by
  apply le_antisymm (max_reflect_le hp hm u)
  have h := max_reflect_le hp hm (p/2-u)
  rwa [show p/2-(p/2-u) = u by ring] at h

private theorem reused_gap_value {p q sample reference num den : ℕ}
    (hp : 0 < p) (hq : 0 < q)
    (hRatio : sample*q = reference*p ∨ sample*q+reference*p = 5*p*q)
    (hGap : ratMaxGap q 21 ((reference : ℚ)/10) = (num : ℚ)/den) :
    ratMaxGap p 21 ((sample : ℚ)/10) = ((p : ℚ)/q)*((num : ℚ)/den) := by
  let s : ℝ := (p : ℝ)/q
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hs : 0 < s := div_pos hpR hqR
  have hPeriod : s*(q : ℝ) = p := by dsimp [s]; field_simp
  have hm : 0 < (21 : ℕ) := by decide
  have hScale := ramsey_max_scale s q 21 ((reference : ℝ)/10) hs
    (by
      refine ⟨q, ?_⟩
      rintro _ ⟨β,rfl⟩
      exact gap_le_period hqR _ hm _ _)
  rw [hPeriod] at hScale
  have hReal :
      ramseyMaxGap p 21 ((sample : ℝ)/10) =
        s*ramseyMaxGap q 21 ((reference : ℝ)/10) := by
    rcases hRatio with h | h
    · have h' : (sample : ℝ)*(q : ℝ) = (reference : ℝ)*(p : ℝ) := by exact_mod_cast h
      rw [← hScale]
      congr 1
      dsimp [s]
      field_simp
      linarith
    · have h' : (sample : ℝ)*(q : ℝ)+(reference : ℝ)*(p : ℝ) =
          5*(p : ℝ)*(q : ℝ) := by exact_mod_cast h
      rw [← hScale, ← max_reflect_eq hpR hm (s*((reference : ℝ)/10))]
      congr 1
      dsimp [s]
      field_simp
      linarith
  apply Rat.cast_injective (α := ℝ)
  have hCast := congrArg (fun x : ℚ => (x : ℝ)) hGap
  push_cast at hCast ⊢
  have hP := cast_rat_maxGap (p := (p : ℚ)) (by exact_mod_cast hp) hm ((sample : ℚ)/10)
  have hQ := cast_rat_maxGap (p := (q : ℚ)) (by exact_mod_cast hq) hm ((reference : ℚ)/10)
  push_cast at hP hQ
  rw [hP, hReal, ← hQ, hCast]

private theorem CompactGapCertificate.sound {representatives : Array GapRepresentative}
    (hRepresentatives : ∀ v ∈ representatives.toList, v.valid = true)
    {p sample : ℕ} (hp : 9 ≤ p) (cert : CompactGapCertificate)
    (hv : cert.valid representatives p sample = true) :
    match cert.gap with
      | none => ¬ ratMaxGap p 21 ((sample : ℚ)/10) ≤ ((p-1)/4 : ℕ)
      | some value => ratMaxGap p 21 ((sample : ℚ)/10) = value ∧ value ≤ ((p-1)/4 : ℕ) := by
  cases cert with
  | rejected i j w =>
    exact GapCertificate.sound hp (.rejected i j w) hv
  | byReference num den index =>
    simp only [CompactGapCertificate.valid] at hv
    cases hIndex : representatives[index]? with
    | none => simp [hIndex] at hv
    | some v =>
      rw [hIndex] at hv
      simp only [Option.any_some, decide_eq_true_eq] at hv
      obtain ⟨hd,hBound,hRatio,hEq⟩ := hv
      have hMem : v ∈ representatives.toList := by
        obtain ⟨hi, h⟩ := Array.getElem?_eq_some_iff.mp hIndex
        rw [← h]
        exact Array.getElem_mem_toList hi
      have hRef := hRepresentatives v hMem
      simp only [GapRepresentative.valid, Bool.and_eq_true, decide_eq_true_eq] at hRef
      have hValid := (GapCertificate.sound hRef.1 (.accepted v.numerator v.denominator
        v.left v.right v.shift) hRef.2).1
      have hDen : 0 < v.denominator := by
        have h := hRef.2
        simp only [GapCertificate.valid, Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1.1.1
      change _ = (num : ℚ)/den ∧ (num : ℚ)/den ≤ _
      refine ⟨?_, (div_le_iff₀ (by exact_mod_cast hd : (0:ℚ) < den)).mpr
        (by exact_mod_cast hBound)⟩
      rw [reused_gap_value (by omega : 0 < p) (by omega : 0 < v.period) hRatio hValid]
      have hx : (num : ℚ)*(v.period : ℚ)*(v.denominator : ℚ) =
          (p : ℚ)*(v.numerator : ℚ)*(den : ℚ) := by exact_mod_cast hEq
      have hpQ : (v.period : ℚ) ≠ 0 := by exact_mod_cast (by omega : v.period ≠ 0)
      have hdQ : (den : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
      have hRefDenQ : (v.denominator : ℚ) ≠ 0 := by exact_mod_cast hDen.ne'
      field_simp
      nlinarith

private theorem gapRow_valid_at {representatives : Array GapRepresentative} {p sample : ℕ} {certificates : List CompactGapCertificate}
    (hv : compactGapRowValid representatives p certificates = true) (hs : sample < 5*p) :
    ∃ h : sample < certificates.length, (certificates[sample]'h).valid representatives p sample = true := by
  simp only [compactGapRowValid, compactGapChunkValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
  have h : sample < certificates.length := by rwa [hv.1]
  refine ⟨h, hv.2 (certificates[sample], sample) ?_⟩
  exact List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem h)

private def tableGap (certificates : ℕ → List CompactGapCertificate) (p sample : ℕ) : Option ℚ :=
  ((certificates p)[sample]?).bind CompactGapCertificate.gap

private theorem ratScreen_eq_of_verified_rows (representatives : Array GapRepresentative)
    (hRepresentatives : ∀ v ∈ representatives.toList, v.valid = true)
    (certificates : ℕ → List CompactGapCertificate)
    (hVerified : ∀ p ∈ Finset.Icc 9 65, compactGapRowValid representatives p (certificates p) = true) :
    ratScreen = screenFromTable (tableGap certificates) := by
  apply screenFromTable_eq
  intro p hp sample hs
  have hs' : sample < 5*p := Finset.mem_range.mp hs
  have hp' := (Finset.mem_Icc.mp hp).1
  obtain ⟨hi,hv⟩ := gapRow_valid_at (hVerified p hp) hs'
  have hGap : tableGap certificates p sample = (certificates p)[sample].gap := by
    simp only [tableGap, List.getElem?_eq_getElem hi, Option.bind_some]
  rw [hGap]
  exact CompactGapCertificate.sound hRepresentatives hp' _ hv

private def intervalsFromTable (gaps : ℕ → ℕ → Option ℚ) : List (ℕ × ℕ × ℚ × ℚ) :=
  (List.range 66).flatMap fun p =>
    if 9 ≤ p then
      (List.range (5*p)).filterMap fun sample =>
        (gaps p sample).map (intervalFromGap p sample)
    else []

private theorem intervalsFromTable_eq (gaps : ℕ → ℕ → Option ℚ) :
    screenFromTable gaps = (intervalsFromTable gaps).toFinset := by
  classical
  ext interval
  simp only [screenFromTable, intervalsFromTable, Finset.mem_biUnion, Finset.mem_Icc,
    Finset.mem_image, Finset.mem_filter, ratSamples, Finset.mem_range, List.mem_toFinset,
    List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨p, ⟨hp, hp'⟩, sample, ⟨hs, ha⟩, he⟩
    refine ⟨p, by omega, ?_⟩
    rw [if_pos hp]
    apply List.mem_filterMap.mpr
    refine ⟨sample, List.mem_range.mpr hs, ?_⟩
    cases hg : gaps p sample with
    | none => simp [hg] at ha
    | some gap => simpa [hg] using he
  · rintro ⟨p,hp,h⟩
    by_cases hp' : 9 ≤ p
    · rw [if_pos hp'] at h
      obtain ⟨sample, hs, he⟩ := List.mem_filterMap.mp h
      refine ⟨p, ⟨hp', by omega⟩, sample, ⟨List.mem_range.mp hs, ?_⟩, ?_⟩
      · cases hg : gaps p sample with
        | none => simp [hg] at he
        | some gap => simp [hg]
      · cases hg : gaps p sample with
        | none => simp [hg] at he
        | some gap => simpa [hg] using he
    · simp [hp'] at h

private theorem intervalsFromTable_eq_map
    (gaps : ℕ → ℕ → Option ℚ) (rows : ℕ → List CoverageInterval)
    (hRows : ∀ p < 66,
      (if 9 ≤ p then
        (List.range (5*p)).filterMap fun sample =>
          (gaps p sample).map (intervalFromGap p sample)
      else []) = (rows p).map CoverageInterval.rational) :
    intervalsFromTable gaps = ((List.range 66).flatMap rows).map CoverageInterval.rational := by
  unfold intervalsFromTable
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro p hp
  exact hRows p (List.mem_range.mp hp)

private theorem rationalRemainder_of_coverage_checks
    (intervals : List CoverageInterval) (examples : Array CoverageInterval)
    (exceptions : List (ℕ × ℕ))
    (hExamples : ∀ v ∈ examples.toList, v.period ≠ 0 ∧ v.denominator ≠ 0)
    (hPos : ∀ v ∈ intervals, v.period ≠ 0 ∧ v.denominator ≠ 0)
    (hSub : ∀ v ∈ examples.toList, v.rational ∈ intervals.map CoverageInterval.rational)
    (hExceptions : exceptions.toFinset ⊆ ramseyTwentyOneRemainingPairs)
    (hUncovered : ∀ q ∈ exceptions, ∀ v ∈ intervals, v.covers q.1 q.2 = false)
    (hRows : ∀ a, 1 ≤ a → a ≤ 32 → ∃ codes, coverageRowValid examples exceptions a codes = true) :
    rationalRemainder (intervals.map CoverageInterval.rational).toFinset = exceptions.toFinset := by
  apply rationalRemainder_of_witnesses _ _ hExceptions
  · intro q hq item hItem hCover
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hItem
    have h' := (integralIntervalCovers_iff q.1 q.2 v.period v.redWidth v.denominator v.lower v.upper
      (hPos v hv).1 (hPos v hv).2).mpr hCover
    have hTrue : v.covers q.1 q.2 = true := decide_eq_true h'
    exact Bool.noConfusion ((hUncovered q (List.mem_toFinset.mp hq) v hv).symm.trans hTrue)
  · rintro ⟨a,b⟩ hq hne
    have hq' : (a,b) ∈ ((Finset.Icc 1 32) ×ˢ (Finset.Icc 1 524)).filter
        (fun q => q.1.Coprime q.2 ∧ 175*q.1+11*q.2 < 5775) := hq
    obtain ⟨hm, hc, hbnd⟩ := Finset.mem_filter.mp hq'
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
    obtain ⟨ha0,ha1⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hb0,hb1⟩ := Finset.mem_Icc.mp hb
    obtain ⟨codes,hValid⟩ := hRows a ha0 ha1
    obtain ⟨i,hi,hCover⟩ := coverageRow_witness hValid hb0 hb1 hc hbnd
      (fun h => hne (List.mem_toFinset.mpr h)) hExamples
    let item := (examples.toList.map CoverageInterval.rational)[i]
    have hItem : item ∈ intervals.map CoverageInterval.rational := by
      have hMem : item ∈ examples.toList.map CoverageInterval.rational := List.getElem_mem hi
      obtain ⟨v,hv,hEq⟩ := List.mem_map.mp hMem
      rw [← hEq]
      exact hSub v hv
    obtain ⟨j,hj,hEq⟩ := List.mem_iff_getElem.mp hItem
    exact ⟨j,hj,hEq.symm ▸ hCover⟩


private theorem concreteIntervalRow0 :
    (if 9 ≤ 0 then
      (List.range (5*0)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 0 sample).map (intervalFromGap 0 sample)
      else []) = (ramseyIntervalsFor 0).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow1 :
    (if 9 ≤ 1 then
      (List.range (5*1)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 1 sample).map (intervalFromGap 1 sample)
      else []) = (ramseyIntervalsFor 1).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow2 :
    (if 9 ≤ 2 then
      (List.range (5*2)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 2 sample).map (intervalFromGap 2 sample)
      else []) = (ramseyIntervalsFor 2).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow3 :
    (if 9 ≤ 3 then
      (List.range (5*3)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 3 sample).map (intervalFromGap 3 sample)
      else []) = (ramseyIntervalsFor 3).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow4 :
    (if 9 ≤ 4 then
      (List.range (5*4)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 4 sample).map (intervalFromGap 4 sample)
      else []) = (ramseyIntervalsFor 4).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow5 :
    (if 9 ≤ 5 then
      (List.range (5*5)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 5 sample).map (intervalFromGap 5 sample)
      else []) = (ramseyIntervalsFor 5).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow6 :
    (if 9 ≤ 6 then
      (List.range (5*6)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 6 sample).map (intervalFromGap 6 sample)
      else []) = (ramseyIntervalsFor 6).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow7 :
    (if 9 ≤ 7 then
      (List.range (5*7)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 7 sample).map (intervalFromGap 7 sample)
      else []) = (ramseyIntervalsFor 7).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow8 :
    (if 9 ≤ 8 then
      (List.range (5*8)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 8 sample).map (intervalFromGap 8 sample)
      else []) = (ramseyIntervalsFor 8).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow9 :
    (if 9 ≤ 9 then
      (List.range (5*9)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 9 sample).map (intervalFromGap 9 sample)
      else []) = (ramseyIntervalsFor 9).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow10 :
    (if 9 ≤ 10 then
      (List.range (5*10)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 10 sample).map (intervalFromGap 10 sample)
      else []) = (ramseyIntervalsFor 10).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow11 :
    (if 9 ≤ 11 then
      (List.range (5*11)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 11 sample).map (intervalFromGap 11 sample)
      else []) = (ramseyIntervalsFor 11).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow12 :
    (if 9 ≤ 12 then
      (List.range (5*12)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 12 sample).map (intervalFromGap 12 sample)
      else []) = (ramseyIntervalsFor 12).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow13 :
    (if 9 ≤ 13 then
      (List.range (5*13)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 13 sample).map (intervalFromGap 13 sample)
      else []) = (ramseyIntervalsFor 13).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow14 :
    (if 9 ≤ 14 then
      (List.range (5*14)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 14 sample).map (intervalFromGap 14 sample)
      else []) = (ramseyIntervalsFor 14).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow15 :
    (if 9 ≤ 15 then
      (List.range (5*15)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 15 sample).map (intervalFromGap 15 sample)
      else []) = (ramseyIntervalsFor 15).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow16 :
    (if 9 ≤ 16 then
      (List.range (5*16)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 16 sample).map (intervalFromGap 16 sample)
      else []) = (ramseyIntervalsFor 16).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow17 :
    (if 9 ≤ 17 then
      (List.range (5*17)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 17 sample).map (intervalFromGap 17 sample)
      else []) = (ramseyIntervalsFor 17).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow18 :
    (if 9 ≤ 18 then
      (List.range (5*18)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 18 sample).map (intervalFromGap 18 sample)
      else []) = (ramseyIntervalsFor 18).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow19 :
    (if 9 ≤ 19 then
      (List.range (5*19)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 19 sample).map (intervalFromGap 19 sample)
      else []) = (ramseyIntervalsFor 19).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow20 :
    (if 9 ≤ 20 then
      (List.range (5*20)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 20 sample).map (intervalFromGap 20 sample)
      else []) = (ramseyIntervalsFor 20).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow21 :
    (if 9 ≤ 21 then
      (List.range (5*21)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 21 sample).map (intervalFromGap 21 sample)
      else []) = (ramseyIntervalsFor 21).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow22 :
    (if 9 ≤ 22 then
      (List.range (5*22)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 22 sample).map (intervalFromGap 22 sample)
      else []) = (ramseyIntervalsFor 22).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow23 :
    (if 9 ≤ 23 then
      (List.range (5*23)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 23 sample).map (intervalFromGap 23 sample)
      else []) = (ramseyIntervalsFor 23).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow24 :
    (if 9 ≤ 24 then
      (List.range (5*24)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 24 sample).map (intervalFromGap 24 sample)
      else []) = (ramseyIntervalsFor 24).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow25 :
    (if 9 ≤ 25 then
      (List.range (5*25)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 25 sample).map (intervalFromGap 25 sample)
      else []) = (ramseyIntervalsFor 25).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow26 :
    (if 9 ≤ 26 then
      (List.range (5*26)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 26 sample).map (intervalFromGap 26 sample)
      else []) = (ramseyIntervalsFor 26).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow27 :
    (if 9 ≤ 27 then
      (List.range (5*27)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 27 sample).map (intervalFromGap 27 sample)
      else []) = (ramseyIntervalsFor 27).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow28 :
    (if 9 ≤ 28 then
      (List.range (5*28)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 28 sample).map (intervalFromGap 28 sample)
      else []) = (ramseyIntervalsFor 28).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow29 :
    (if 9 ≤ 29 then
      (List.range (5*29)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 29 sample).map (intervalFromGap 29 sample)
      else []) = (ramseyIntervalsFor 29).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow30 :
    (if 9 ≤ 30 then
      (List.range (5*30)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 30 sample).map (intervalFromGap 30 sample)
      else []) = (ramseyIntervalsFor 30).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow31 :
    (if 9 ≤ 31 then
      (List.range (5*31)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 31 sample).map (intervalFromGap 31 sample)
      else []) = (ramseyIntervalsFor 31).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow32 :
    (if 9 ≤ 32 then
      (List.range (5*32)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 32 sample).map (intervalFromGap 32 sample)
      else []) = (ramseyIntervalsFor 32).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow33 :
    (if 9 ≤ 33 then
      (List.range (5*33)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 33 sample).map (intervalFromGap 33 sample)
      else []) = (ramseyIntervalsFor 33).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow34 :
    (if 9 ≤ 34 then
      (List.range (5*34)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 34 sample).map (intervalFromGap 34 sample)
      else []) = (ramseyIntervalsFor 34).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow35 :
    (if 9 ≤ 35 then
      (List.range (5*35)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 35 sample).map (intervalFromGap 35 sample)
      else []) = (ramseyIntervalsFor 35).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow36 :
    (if 9 ≤ 36 then
      (List.range (5*36)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 36 sample).map (intervalFromGap 36 sample)
      else []) = (ramseyIntervalsFor 36).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow37 :
    (if 9 ≤ 37 then
      (List.range (5*37)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 37 sample).map (intervalFromGap 37 sample)
      else []) = (ramseyIntervalsFor 37).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow38 :
    (if 9 ≤ 38 then
      (List.range (5*38)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 38 sample).map (intervalFromGap 38 sample)
      else []) = (ramseyIntervalsFor 38).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow39 :
    (if 9 ≤ 39 then
      (List.range (5*39)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 39 sample).map (intervalFromGap 39 sample)
      else []) = (ramseyIntervalsFor 39).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow40 :
    (if 9 ≤ 40 then
      (List.range (5*40)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 40 sample).map (intervalFromGap 40 sample)
      else []) = (ramseyIntervalsFor 40).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow41 :
    (if 9 ≤ 41 then
      (List.range (5*41)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 41 sample).map (intervalFromGap 41 sample)
      else []) = (ramseyIntervalsFor 41).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow42 :
    (if 9 ≤ 42 then
      (List.range (5*42)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 42 sample).map (intervalFromGap 42 sample)
      else []) = (ramseyIntervalsFor 42).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow43 :
    (if 9 ≤ 43 then
      (List.range (5*43)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 43 sample).map (intervalFromGap 43 sample)
      else []) = (ramseyIntervalsFor 43).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow44 :
    (if 9 ≤ 44 then
      (List.range (5*44)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 44 sample).map (intervalFromGap 44 sample)
      else []) = (ramseyIntervalsFor 44).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow45 :
    (if 9 ≤ 45 then
      (List.range (5*45)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 45 sample).map (intervalFromGap 45 sample)
      else []) = (ramseyIntervalsFor 45).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow46 :
    (if 9 ≤ 46 then
      (List.range (5*46)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 46 sample).map (intervalFromGap 46 sample)
      else []) = (ramseyIntervalsFor 46).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow47 :
    (if 9 ≤ 47 then
      (List.range (5*47)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 47 sample).map (intervalFromGap 47 sample)
      else []) = (ramseyIntervalsFor 47).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow48 :
    (if 9 ≤ 48 then
      (List.range (5*48)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 48 sample).map (intervalFromGap 48 sample)
      else []) = (ramseyIntervalsFor 48).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow49 :
    (if 9 ≤ 49 then
      (List.range (5*49)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 49 sample).map (intervalFromGap 49 sample)
      else []) = (ramseyIntervalsFor 49).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow50 :
    (if 9 ≤ 50 then
      (List.range (5*50)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 50 sample).map (intervalFromGap 50 sample)
      else []) = (ramseyIntervalsFor 50).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow51 :
    (if 9 ≤ 51 then
      (List.range (5*51)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 51 sample).map (intervalFromGap 51 sample)
      else []) = (ramseyIntervalsFor 51).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow52 :
    (if 9 ≤ 52 then
      (List.range (5*52)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 52 sample).map (intervalFromGap 52 sample)
      else []) = (ramseyIntervalsFor 52).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow53 :
    (if 9 ≤ 53 then
      (List.range (5*53)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 53 sample).map (intervalFromGap 53 sample)
      else []) = (ramseyIntervalsFor 53).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow54 :
    (if 9 ≤ 54 then
      (List.range (5*54)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 54 sample).map (intervalFromGap 54 sample)
      else []) = (ramseyIntervalsFor 54).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow55 :
    (if 9 ≤ 55 then
      (List.range (5*55)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 55 sample).map (intervalFromGap 55 sample)
      else []) = (ramseyIntervalsFor 55).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow56 :
    (if 9 ≤ 56 then
      (List.range (5*56)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 56 sample).map (intervalFromGap 56 sample)
      else []) = (ramseyIntervalsFor 56).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow57 :
    (if 9 ≤ 57 then
      (List.range (5*57)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 57 sample).map (intervalFromGap 57 sample)
      else []) = (ramseyIntervalsFor 57).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow58 :
    (if 9 ≤ 58 then
      (List.range (5*58)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 58 sample).map (intervalFromGap 58 sample)
      else []) = (ramseyIntervalsFor 58).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow59 :
    (if 9 ≤ 59 then
      (List.range (5*59)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 59 sample).map (intervalFromGap 59 sample)
      else []) = (ramseyIntervalsFor 59).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow60 :
    (if 9 ≤ 60 then
      (List.range (5*60)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 60 sample).map (intervalFromGap 60 sample)
      else []) = (ramseyIntervalsFor 60).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow61 :
    (if 9 ≤ 61 then
      (List.range (5*61)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 61 sample).map (intervalFromGap 61 sample)
      else []) = (ramseyIntervalsFor 61).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow62 :
    (if 9 ≤ 62 then
      (List.range (5*62)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 62 sample).map (intervalFromGap 62 sample)
      else []) = (ramseyIntervalsFor 62).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow63 :
    (if 9 ≤ 63 then
      (List.range (5*63)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 63 sample).map (intervalFromGap 63 sample)
      else []) = (ramseyIntervalsFor 63).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow64 :
    (if 9 ≤ 64 then
      (List.range (5*64)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 64 sample).map (intervalFromGap 64 sample)
      else []) = (ramseyIntervalsFor 64).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRow65 :
    (if 9 ≤ 65 then
      (List.range (5*65)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows 65 sample).map (intervalFromGap 65 sample)
      else []) = (ramseyIntervalsFor 65).map CoverageInterval.rational := by
  decide +kernel

private theorem concreteIntervalRows (p : ℕ) (hp : p < 66) :
    (if 9 ≤ p then
      (List.range (5*p)).filterMap fun sample =>
        (tableGap ramseyCompactGapRows p sample).map (intervalFromGap p sample)
      else []) = (ramseyIntervalsFor p).map CoverageInterval.rational := by
  interval_cases p
  · exact concreteIntervalRow0
  · exact concreteIntervalRow1
  · exact concreteIntervalRow2
  · exact concreteIntervalRow3
  · exact concreteIntervalRow4
  · exact concreteIntervalRow5
  · exact concreteIntervalRow6
  · exact concreteIntervalRow7
  · exact concreteIntervalRow8
  · exact concreteIntervalRow9
  · exact concreteIntervalRow10
  · exact concreteIntervalRow11
  · exact concreteIntervalRow12
  · exact concreteIntervalRow13
  · exact concreteIntervalRow14
  · exact concreteIntervalRow15
  · exact concreteIntervalRow16
  · exact concreteIntervalRow17
  · exact concreteIntervalRow18
  · exact concreteIntervalRow19
  · exact concreteIntervalRow20
  · exact concreteIntervalRow21
  · exact concreteIntervalRow22
  · exact concreteIntervalRow23
  · exact concreteIntervalRow24
  · exact concreteIntervalRow25
  · exact concreteIntervalRow26
  · exact concreteIntervalRow27
  · exact concreteIntervalRow28
  · exact concreteIntervalRow29
  · exact concreteIntervalRow30
  · exact concreteIntervalRow31
  · exact concreteIntervalRow32
  · exact concreteIntervalRow33
  · exact concreteIntervalRow34
  · exact concreteIntervalRow35
  · exact concreteIntervalRow36
  · exact concreteIntervalRow37
  · exact concreteIntervalRow38
  · exact concreteIntervalRow39
  · exact concreteIntervalRow40
  · exact concreteIntervalRow41
  · exact concreteIntervalRow42
  · exact concreteIntervalRow43
  · exact concreteIntervalRow44
  · exact concreteIntervalRow45
  · exact concreteIntervalRow46
  · exact concreteIntervalRow47
  · exact concreteIntervalRow48
  · exact concreteIntervalRow49
  · exact concreteIntervalRow50
  · exact concreteIntervalRow51
  · exact concreteIntervalRow52
  · exact concreteIntervalRow53
  · exact concreteIntervalRow54
  · exact concreteIntervalRow55
  · exact concreteIntervalRow56
  · exact concreteIntervalRow57
  · exact concreteIntervalRow58
  · exact concreteIntervalRow59
  · exact concreteIntervalRow60
  · exact concreteIntervalRow61
  · exact concreteIntervalRow62
  · exact concreteIntervalRow63
  · exact concreteIntervalRow64
  · exact concreteIntervalRow65

private theorem concreteExceptions :
    ramseyCoverageExceptions.toFinset ⊆ ramseyTwentyOneRemainingPairs := by
  decide +kernel

theorem wishpool_solution : wishpool_target_prop := by
  have hValid : ∀ v ∈ ramseyRepresentatives.toList, v.valid = true :=
    List.all_eq_true.mp ramseyRepresentativeListValid
  have hScreen := ratScreen_eq_of_verified_rows ramseyRepresentatives hValid
    ramseyCompactGapRows (fun p hp =>
    ramseyCompactGapRows_valid p (Finset.mem_Icc.mp hp).1 (Finset.mem_Icc.mp hp).2)
  rw [intervalsFromTable_eq, intervalsFromTable_eq_map _ _ concreteIntervalRows] at hScreen
  change ratScreen = (ramseyIntervals.map CoverageInterval.rational).toFinset at hScreen
  apply finiteVerification_of_screen _ hScreen pair_card ramseyIntervals_card
  have hRemaining := rationalRemainder_of_coverage_checks ramseyIntervals ramseyCoverageIntervals
    ramseyCoverageExceptions ramseyCoverageExamplesPositive ramseyIntervalsPositive
    ramseyCoverageExamplesRecorded concreteExceptions ramseyCoverageExceptionsUncovered
    (fun a ha ha' => ⟨_, ramseyCoverageRow_valid a ha ha'⟩)
  rw [hRemaining]
  decide +kernel
