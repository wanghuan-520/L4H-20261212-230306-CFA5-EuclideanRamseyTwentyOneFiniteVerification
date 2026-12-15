import Scaling

def normalizedCell (i j w : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let s := i+j
  let h := j-i
  let g := Nat.gcd h w
  let h' := h/g
  let w' := w/g
  let f := if h' % 2 = s % 2 then 1 else 2
  ((s-f*h')/2, (s+f*h')/2, f*w', g/f)

def isNormalized (i j w : ℕ) : Bool :=
  decide ((normalizedCell i j w).2.2.2 = 1)

private def normalizationIsValid (i j w : Fin 21) : Prop :=
  let (i',j',w',t) := normalizedCell i j w
  if i.val < j.val && w.val < j.val-i.val && i.val+j.val ≤ 20 then
    i' < j' ∧ j' ≤ 20 ∧ w' < j'-i' ∧ i'+j' ≤ 20 ∧
      isNormalized i' j' w' = true ∧ 0 < t ∧ i.val+j.val = i'+j' ∧
      j.val-i.val = t*(j'-i') ∧ w.val = t*w'
  else True

private instance (i j w : Fin 21) : Decidable (normalizationIsValid i j w) := by
  unfold normalizationIsValid
  split <;> infer_instance

theorem normalizedCell_valid_finite (j : Fin 21) :
    ∀ i w : Fin 21, normalizationIsValid i j w := by
  fin_cases j <;> decide +kernel


def normalizedCells (start count : ℕ) : List (ℕ × ℕ × ℕ) :=
  (halfCells start count).filter fun (i,j,w) => isNormalized i j w

def normalizedPackedBlock (p sample num den start count : ℕ) (codes : List ℕ) : Bool :=
  let cells := normalizedCells start count
  decide (codes.length = cells.length) &&
    (cells.zip codes).all fun ((i,j,w),code) =>
      packedCellBound p sample i j w (num*(10*(j-i))/den) code

def normalizedBlock (p sample num den start count : ℕ) : Bool :=
  (normalizedCells start count).all fun (i,j,w) =>
    natCellBound p sample i j w (num*(10*(j-i))/den)

private theorem blockCells_mem' (start count i j w : ℕ) :
    (i,j,w) ∈ blockCells start count ↔ start ≤ j ∧ j < start+count ∧ i < j ∧ w < j-i := by
  simp only [blockCells, List.mem_flatMap, List.mem_range'_1, List.mem_range,
    List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, rfl, rfl, rfl⟩
    exact ⟨ha.1,ha.2,hb,hc⟩
  · rintro ⟨ha,hb,hi,hw⟩
    exact ⟨j,⟨ha,hb⟩,i,hi,w,hw,rfl,rfl,rfl⟩

theorem normalizedPackedBlock_sound {p sample num den start count : ℕ} {codes : List ℕ}
    (hp : 0 < p) (h : normalizedPackedBlock p sample num den start count codes = true) :
    normalizedBlock p sample num den start count = true := by
  simp only [normalizedPackedBlock, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  apply List.all_eq_true.mpr
  rintro ⟨i,j,w⟩ hm
  obtain ⟨code,hcode⟩ := zip_has_right h.1.symm hm
  have hcell : (i,j,w) ∈ blockCells start count :=
    (List.mem_filter.mp (List.mem_filter.mp hm).1).1
  have hij := ((blockCells_mem' ..).mp hcell).2.2.1
  exact packedCellBound_sound hp hij (h.2 ((i,j,w),code) hcode)

theorem normalizedBlock_append (p sample num den start a b : ℕ)
    (ha : normalizedBlock p sample num den start a = true)
    (hb : normalizedBlock p sample num den (start+a) b = true) :
    normalizedBlock p sample num den start (a+b) = true := by
  unfold normalizedBlock normalizedCells halfCells blockCells at *
  rw [← List.range'_append_1, List.flatMap_append, List.filter_append,
    List.filter_append, List.all_append, ha, hb]
  rfl

theorem halfBlock_of_normalized {p sample num den : ℕ}
    (hp : 0 < p) (h : normalizedBlock p sample num den 0 21 = true) :
    halfBlock p sample num den 0 21 = true := by
  apply List.all_eq_true.mpr
  rintro ⟨i,j,w⟩ hm
  obtain ⟨_,hj,hi,hw⟩ := (blockCells_mem' ..).mp hm
  simp only
  split
  · rename_i hs
    let iFin : Fin 21 := ⟨i, by omega⟩
    let jFin : Fin 21 := ⟨j, by omega⟩
    let wFin : Fin 21 := ⟨w, by omega⟩
    have hnorm := normalizedCell_valid_finite jFin iFin wFin
    rcases he : normalizedCell i j w with ⟨i',j',w',t⟩
    simp only [normalizationIsValid, iFin, jFin, wFin, he, hi, hw, hs, if_true] at hnorm
    obtain ⟨hi', hj', hw', hs', hcanon, ht, hsum, hdiff, hshift⟩ := hnorm
    have hm' : (i',j',w') ∈ normalizedCells 0 21 := by
      have hh := (blockCells_mem' 0 21 i' j' w').mpr ⟨Nat.zero_le _, by omega, hi', hw'⟩
      simp [normalizedCells, halfCells, hh, hs', hcanon]
    have hcheck := List.all_eq_true.mp h (i',j',w') hm'
    exact natCellBound_scale hp hi hw.le ht hsum hdiff hshift hcheck
  · rfl
