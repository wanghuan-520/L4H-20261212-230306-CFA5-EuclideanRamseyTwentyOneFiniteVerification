import RamseyGapRepresentatives36

def ramseyRepresentatives40 : List GapRepresentative := [
  ⟨31, 5, 7, 1, 9, 11, 1⟩,
  ⟨31, 50, 34, 5, 0, 10, 9⟩,
  ⟨32, 3, 114, 17, 0, 17, 9⟩,
  ⟨32, 4, 48, 7, 1, 15, 6⟩
]

theorem ramseyRepresentatives40Valid : ramseyRepresentatives40.all GapRepresentative.valid = true := by
  decide +kernel
