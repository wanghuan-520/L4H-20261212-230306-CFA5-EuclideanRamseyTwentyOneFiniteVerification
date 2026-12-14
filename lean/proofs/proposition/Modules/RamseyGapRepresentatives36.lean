import RamseyGapRepresentatives32

def ramseyRepresentatives36 : List GapRepresentative := [
  ⟨29, 43, 33, 5, 8, 9, 0⟩,
  ⟨29, 70, 67, 10, 2, 12, 1⟩,
  ⟨30, 4, 32, 5, 7, 9, 1⟩,
  ⟨31, 4, 131, 20, 1, 5, 3⟩
]

theorem ramseyRepresentatives36Valid : ramseyRepresentatives36.all GapRepresentative.valid = true := by
  decide +kernel
