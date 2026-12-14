import Mathlib
import RamseyCompactGapRows

def integralIntervalCovers (a b p s den : ℕ) (lo hi : ℤ) : Prop :=
  let lower := 2*(b : ℤ)*lo-(a : ℤ)*((p : ℤ)-2*(s : ℤ))*den
  let upper := 2*(b : ℤ)*hi-(a : ℤ)*2*(s : ℤ)*den
  show Prop from -((-lower) / ((p*den : ℕ) : ℤ)) ≤ upper / ((p*den : ℕ) : ℤ)

instance (a b p s den : ℕ) (lo hi : ℤ) :
    Decidable (integralIntervalCovers a b p s den lo hi) := by
  unfold integralIntervalCovers
  infer_instance

structure CoverageInterval where
  period : ℕ
  redWidth : ℕ
  denominator : ℕ
  lower : ℤ
  upper : ℤ

def CoverageInterval.rational (v : CoverageInterval) : ℕ × ℕ × ℚ × ℚ :=
  (v.period,v.redWidth,(v.lower : ℚ)/v.denominator,(v.upper : ℚ)/v.denominator)

def CoverageInterval.covers (v : CoverageInterval) (a b : ℕ) : Bool :=
  decide (integralIntervalCovers a b v.period v.redWidth v.denominator v.lower v.upper)

def coverageIndex (code : Char) : ℕ :=
  if code.toNat ≥ 'a'.toNat then code.toNat-'a'.toNat else 26+(code.toNat-'0'.toNat)

def coverageRowValid (intervals : Array CoverageInterval)
    (exceptions : List (ℕ × ℕ)) (a : ℕ) (codes : String) : Bool :=
  (codes.toList.zipIdx 1).all (fun (code,b) =>
    if decide (a.Coprime b ∧ 175*a+11*b<5775) && !exceptions.contains (a,b) then
      (intervals[coverageIndex code]?).any (fun v => v.covers a b)
    else true) && decide (codes.toList.length = 524)
