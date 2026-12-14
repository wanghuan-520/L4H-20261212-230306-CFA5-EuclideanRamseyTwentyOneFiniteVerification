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

def coverageChunkValid (intervals : Array CoverageInterval)
    (exceptions : List (ℕ × ℕ)) (a start : ℕ) (codes : List ℕ) : Bool :=
  (codes.zipIdx start).all (fun (index,b) =>
    if decide (a.Coprime b ∧ 175*a+11*b<5775) && !exceptions.contains (a,b) then
      (intervals[index]?).any (fun v => v.covers a b)
    else true)

def coverageRowValid (intervals : Array CoverageInterval)
    (exceptions : List (ℕ × ℕ)) (a : ℕ) (codes : List ℕ) : Bool :=
  coverageChunkValid intervals exceptions a 1 codes && decide (codes.length = 524)

theorem coverageChunkValid_append (intervals : Array CoverageInterval)
    (exceptions : List (ℕ × ℕ)) (a start : ℕ) (xs ys : List ℕ)
    (hx : coverageChunkValid intervals exceptions a start xs = true)
    (hy : coverageChunkValid intervals exceptions a (start + xs.length) ys = true) :
    coverageChunkValid intervals exceptions a start (xs ++ ys) = true := by
  simp only [coverageChunkValid] at *
  rw [List.zipIdx_append, List.all_append, hx, hy]
  rfl

theorem coverageRowValid_of_chunks (intervals : Array CoverageInterval)
    (exceptions : List (ℕ × ℕ)) (a : ℕ) (codes : List ℕ)
    (hcheck : coverageChunkValid intervals exceptions a 1 codes = true)
    (hlen : codes.length = 524) :
    coverageRowValid intervals exceptions a codes = true := by
  simp [coverageRowValid, hcheck, hlen]
