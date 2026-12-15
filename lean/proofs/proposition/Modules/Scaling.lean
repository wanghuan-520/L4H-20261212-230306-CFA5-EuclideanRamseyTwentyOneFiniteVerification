import Rotation

theorem periodicCover_scale {r : ℕ → ℤ} {p b t : ℤ}
    (ht : 0 < t) (h : periodicCover r p b) :
    periodicCover (fun k => t*r k) (t*p) (t*b) := by
  intro x
  obtain ⟨k,hk,m,h₁,h₂⟩ := h (x/t)
  have hrem₁ : 0 ≤ x%t := Int.emod_nonneg _ ht.ne'
  have hrem₂ : x%t < t := Int.emod_lt_of_pos _ ht
  have hq : x = t*(x/t) + x%t := (Int.mul_ediv_add_emod x t).symm
  have he : x - (t * r k + m * (t*p)) = t*(x/t-(r k+m*p)) + x%t := by
    linear_combination hq
  refine ⟨k,hk,m,?_⟩
  rw [he]
  constructor
  · exact add_nonneg (mul_nonneg ht.le h₁) hrem₁
  · have hx : x/t - (r k+m*p) ≤ b-1 := by omega
    calc
      _ ≤ t*(b-1) + x%t := add_le_add_left (mul_le_mul_of_nonneg_left hx ht.le) _
      _ < t*b := by linarith


theorem natCellBound_scale {p sample i j w i' j' w' t num den : ℕ}
    (hp : 0 < p) (hij : i < j) (hw : w ≤ j-i) (ht : 0 < t)
    (hs : i+j = i'+j') (hh : j-i = t*(j'-i')) (hw' : w = t*w')
    (h : natCellBound p sample i' j' w' (num*(10*(j'-i'))/den) = true) :
    natCellBound p sample i j w (num*(10*(j-i))/den) = true := by
  have hsmall : i' < j' := by
    by_contra! hle
    simp [Nat.sub_eq_zero_of_le hle] at hh
    omega
  have hres (k : ℕ) :
      natResidue p sample i j w k = t * natResidue p sample i' j' w' k := by
    unfold natResidue
    dsimp only
    rw [hs, hh, hw', ← Nat.mul_sub_left_distrib]
    let a := i'+j'+10*p-k
    change (sample*(t*(j'-i'))*k*a + 10*p*(t*(j'-i'-w'))*k) % (10*(t*(j'-i'))*p) =
      t*((sample*(j'-i')*k*a + 10*p*(j'-i'-w')*k) % (10*(j'-i')*p))
    have hnum : sample*(t*(j'-i'))*k*a + 10*p*(t*(j'-i'-w'))*k =
        t*(sample*(j'-i')*k*a + 10*p*(j'-i'-w')*k) := by ring
    have hden : 10*(t*(j'-i'))*p = t*(10*(j'-i')*p) := by ring
    rw [hnum, hden, Nat.mul_mod_mul_left]
  have hperiod : 10*(j-i)*p = t*(10*(j'-i')*p) := by rw [hh]; ring
  have hbound : t*(num*(10*(j'-i'))/den) ≤ num*(10*(j-i))/den := by
    have hnum : t*(num*(10*(j'-i'))) = num*(10*(j-i)) := by rw [hh]; ring
    exact (Nat.mul_div_le_mul_div_assoc t (num*(10*(j'-i'))) den).trans_eq
      (congrArg (fun a => a / den) hnum)
  have hcov := periodicCover_scale (show (0 : ℤ) < t by exact_mod_cast ht)
    (covers_of_natCellBound hp hsmall h)
  apply natCellBound_of_periodicCover hp hij
  intro x
  obtain ⟨k,hk,m,h₁,h₂⟩ := hcov x
  refine ⟨k,hk,m,?_⟩
  dsimp only
  rw [hres, hperiod]
  push_cast
  exact ⟨h₁,h₂.trans_le (by exact_mod_cast hbound)⟩
