import RamseyGapRepresentatives220

def ramseyRepresentatives224 : List GapRepresentative := [
  ⟨61, 125, 15, 1, 8, 9, 0⟩,
  ⟨61, 147, 73, 5, 2, 12, 1⟩,
  ⟨62, 5, 27, 2, 9, 11, 1⟩,
  ⟨62, 6, 240, 17, 0, 17, 9⟩
]

theorem ramseyRepresentatives224Valid : ramseyRepresentatives224.all GapRepresentative.valid = true := by
  decide +kernel
