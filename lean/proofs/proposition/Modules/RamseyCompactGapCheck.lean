-- This dependency keeps certificate checks sequential in the bounded build environment.
import Chain

structure GapRepresentative where
  period : ℕ
  sample : ℕ
  numerator : ℕ
  denominator : ℕ
  left : ℕ
  right : ℕ
  shift : ℕ

def GapRepresentative.valid (v : GapRepresentative) : Bool :=
  decide (9 ≤ v.period) &&
    (GapCertificate.accepted v.numerator v.denominator v.left v.right v.shift).valid
      v.period v.sample

inductive CompactGapCertificate where
  | byReference (numerator denominator index : ℕ)
  | rejected (left right shift : ℕ)

def CompactGapCertificate.gap : CompactGapCertificate → Option ℚ
  | .byReference num den _ => some ((num : ℚ)/den)
  | .rejected _ _ _ => none

def CompactGapCertificate.valid (representatives : Array GapRepresentative)
    (p sample : ℕ) : CompactGapCertificate → Bool
  | .byReference num den index =>
      (representatives[index]?).any fun v =>
        decide (0 < den ∧ num ≤ ((p-1)/4)*den ∧
          (sample*v.period = v.sample*p ∨ sample*v.period+v.sample*p = 5*p*v.period) ∧
          num*v.period*v.denominator = p*v.numerator*den)
  | .rejected i j w => (GapCertificate.rejected i j w).valid p sample

def compactGapChunkValid (representatives : Array GapRepresentative) (p start : ℕ)
    (certificates : List CompactGapCertificate) : Bool :=
  (certificates.zipIdx start).all (fun (cert,sample) => cert.valid representatives p sample)

def compactGapRowValid (representatives : Array GapRepresentative) (p : ℕ)
    (certificates : List CompactGapCertificate) : Bool :=
  decide (certificates.length = 5*p) && compactGapChunkValid representatives p 0 certificates

theorem compactGapChunk_append {representatives : Array GapRepresentative} {p start : ℕ}
    {left right : List CompactGapCertificate}
    (hl : compactGapChunkValid representatives p start left = true)
    (hr : compactGapChunkValid representatives p (start+left.length) right = true) :
    compactGapChunkValid representatives p start (left++right) = true := by
  unfold compactGapChunkValid at *
  rw [List.zipIdx_append, List.all_append, hl, hr]
  rfl

theorem compactGapRow_of_chunk {representatives : Array GapRepresentative} {p : ℕ}
    {certificates : List CompactGapCertificate}
    (hLength : certificates.length = 5*p)
    (hChecked : compactGapChunkValid representatives p 0 certificates = true) :
    compactGapRowValid representatives p certificates = true := by
  simp [compactGapRowValid,hLength,hChecked]

def representativeBlock (v : GapRepresentative) (s n : ℕ) : Bool :=
  (((List.range' s n).flatMap fun j =>
    (List.range j).flatMap fun i =>
      (List.range (j-i)).map fun w => (i,j,w)).all fun (i,j,w) =>
        natCellBound v.period v.sample i j w (v.numerator*(10*(j-i))/v.denominator))

theorem packedRepresentative_sound (v : GapRepresentative) (s n : ℕ) (codes : List ℕ)
    (hp : 0 < v.period)
    (h : packedBlockBound v.period v.sample v.numerator v.denominator s n codes = true) :
    representativeBlock v s n = true :=
  packedBlockBound_sound hp h

theorem representativeBlock_append (v : GapRepresentative) (s m n : ℕ)
    (h₁ : representativeBlock v s m = true)
    (h₂ : representativeBlock v (s+m) n = true) :
    representativeBlock v s (m+n) = true := by
  unfold representativeBlock at *
  rw [← List.range'_append_1, List.flatMap_append, List.all_append, h₁, h₂]
  rfl

theorem representative_valid_of_blocks (v : GapRepresentative)
    (hPeriod : decide (9 ≤ v.period) = true)
    (hBounds : decide (0 < v.denominator ∧ v.right < 21 ∧ v.left < v.right ∧
      v.shift < v.right-v.left ∧ v.numerator ≤ ((v.period-1)/4)*v.denominator) = true)
    (hWitness : decide (intGapCore v.period v.sample v.left v.right v.shift *
      (v.denominator : ℤ) = (v.numerator : ℤ)*(10*((v.right : ℤ)-v.left))) = true)
    (hZero : decide (zeroGap v.period v.sample * (v.denominator : ℤ) ≤
      (v.numerator : ℤ)*10) = true)
    (hCells : representativeBlock v 0 21 = true) :
    v.valid = true := by
  simp only [GapRepresentative.valid, GapCertificate.valid, natUpper]
  rw [hPeriod, hBounds, hWitness, hZero]
  have hc := hCells
  unfold representativeBlock at hc
  unfold cellIndices
  rw [List.range_eq_range', hc]
  rfl
