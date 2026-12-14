import RamseyGapRepresentatives28

def ramseyRepresentatives32 : List GapRepresentative := [
  ⟨29, 4, 32, 5, 7, 9, 1⟩,
  ⟨29, 5, 17, 3, 1, 7, 4⟩,
  ⟨29, 11, 7, 1, 8, 9, 0⟩,
  ⟨29, 35, 7, 1, 9, 11, 0⟩
]

theorem ramseyRepresentatives32Valid : ramseyRepresentatives32.all GapRepresentative.valid = true := by
  decide +kernel
