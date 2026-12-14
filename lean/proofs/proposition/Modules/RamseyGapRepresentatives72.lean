import RamseyGapRepresentatives68

def ramseyRepresentatives72 : List GapRepresentative := [
  ⟨38, 5, 8, 1, 0, 4, 3⟩,
  ⟨38, 7, 43, 5, 8, 9, 0⟩,
  ⟨38, 56, 60, 7, 1, 15, 8⟩,
  ⟨38, 61, 44, 5, 1, 11, 9⟩
]

theorem ramseyRepresentatives72Valid : ramseyRepresentatives72.all GapRepresentative.valid = true := by
  decide +kernel
