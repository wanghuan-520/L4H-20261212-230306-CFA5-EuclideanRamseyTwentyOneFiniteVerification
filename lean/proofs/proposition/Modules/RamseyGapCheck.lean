import Mathlib.Data.Rat.Defs
import Mathlib.Data.List.Sort

def intResidue (p sample i j w k : ℕ) : ℤ :=
  let h : ℤ := (j : ℤ) - i
  let b : ℤ := 10 * (p : ℤ) * w - (sample : ℤ) * h * ((i : ℤ) + j)
  (-(sample : ℤ)*h*(k : ℤ)^2-b*k) % ((10 : ℤ)*h*p)

def intValues (p sample i j w : ℕ) : List ℤ :=
  ((List.range 21).map (intResidue p sample i j w)).insertionSort (· ≤ ·)

def intGapCore (p sample i j w : ℕ) : ℤ :=
  let xs := intValues p sample i j w
  let period : ℤ := 10 * ((j : ℤ) - i) * p
  ((xs.zip xs.tail).map (fun e => e.2-e.1) ++ [period - xs.getLastD 0]).foldl max 0

def cellIndices (m : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range m).flatMap fun j =>
    (List.range j).flatMap fun i =>
      (List.range (j-i)).map fun w => (i,j,w)

def gapFromList (xs : List ℤ) (period : ℤ) : ℤ :=
  ((xs.zip xs.tail).map (fun e => e.2-e.1) ++ [period - xs.getLastD 0]).foldl max 0

def zeroResidue (p sample k : ℕ) : ℤ :=
  (-(sample : ℤ)*(k : ℤ)^2) % (10 * (p : ℤ))

def zeroValues (p sample : ℕ) : List ℤ :=
  ((List.range 21).map (zeroResidue p sample)).insertionSort (· ≤ ·)

def zeroGap (p sample : ℕ) : ℤ :=
  gapFromList (zeroValues p sample) (10 * (p : ℤ))

def natResidue (p sample i j w k : ℕ) : ℕ :=
  let h := j-i
  (sample*h*k*(i+j+10*p-k) + 10*p*(h-w)*k) % (10*h*p)

def natValues (p sample i j w : ℕ) : List ℕ :=
  ((List.range 21).map (natResidue p sample i j w)).insertionSort (· ≤ ·)

def natGapBound (period bound first : ℕ) : ℕ → List ℕ → Bool
  | prev, [] => decide (period+first ≤ bound+prev)
  | prev, next::tail => decide (next ≤ bound+prev) && natGapBound period bound first next tail

def natCellBound (p sample i j w bound : ℕ) : Bool :=
  match natValues p sample i j w with
  | [] => false
  | first :: tail => natGapBound (10*(j-i)*p) bound 0 first tail

def coverBits (bound : ℕ) (xs : List ℕ) : ℕ :=
  xs.foldl (fun bits x => bits ||| (((1 <<< bound)-1) <<< x)) 0

def bitsCover (circumference bound : ℕ) (xs : List ℕ) : Bool :=
  let bits := coverBits bound xs
  let modulus := 1 <<< circumference
  decide ((bits ||| (bits >>> circumference)) % modulus = modulus - 1)

def bitsCellBound (p sample i j w bound : ℕ) : Bool :=
  bitsCover (10*(j-i)*p) bound ((List.range 21).map (natResidue p sample i j w))

def bitsUpper (p sample num den : ℕ) : Bool :=
  decide (zeroGap p sample * (den : ℤ) ≤ (num : ℤ)*10) &&
    (cellIndices 21).all fun (i,j,w) => bitsCellBound p sample i j w (num*(10*(j-i))/den)

inductive GapCertificate where
  | accepted (numerator denominator i j shift : ℕ)
  | rejected (i j shift : ℕ)

def GapCertificate.gap : GapCertificate → Option ℚ
  | .accepted num den _ _ _ => some ((num : ℚ)/den)
  | .rejected _ _ _ => none

def GapCertificate.valid (p sample : ℕ) : GapCertificate → Bool
  | .accepted num den i j w =>
      decide (0 < den ∧ j < 21 ∧ i < j ∧ w < j-i ∧ num ≤ ((p-1)/4)*den) &&
      decide (intGapCore p sample i j w * (den : ℤ) = (num : ℤ)*(10*((j : ℤ)-i))) &&
      bitsUpper p sample num den
  | .rejected i j w =>
      decide (j < 21 ∧ i < j ∧ w < j-i) &&
      !natCellBound p sample i j w (10*(j-i)*((p-1)/4))

def gapRowValid (p : ℕ) (certificates : List GapCertificate) : Bool :=
  decide (certificates.length = 5*p) &&
    certificates.zipIdx.all (fun (cert,sample) => cert.valid p sample)

def gapChunkValid (p start : ℕ) (certificates : List GapCertificate) : Bool :=
  (certificates.zipIdx start).all (fun (cert,sample) => cert.valid p sample)

theorem gapChunk_append {p start : ℕ} {left right : List GapCertificate}
    (hl : gapChunkValid p start left = true)
    (hr : gapChunkValid p (start+left.length) right = true) :
    gapChunkValid p start (left++right) = true := by
  unfold gapChunkValid at *
  rw [List.zipIdx_append, List.all_append, hl, hr]
  rfl

theorem gapRow_of_chunk {p : ℕ} {certificates : List GapCertificate}
    (hLength : certificates.length = 5*p)
    (hChecked : gapChunkValid p 0 certificates = true) :
    gapRowValid p certificates = true := by
  unfold gapRowValid
  rw [hLength, show certificates.zipIdx.all (fun (cert,sample) => cert.valid p sample) = true from hChecked]
  simp
