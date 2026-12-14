import RamseyGapRepresentatives96

def ramseyRepresentatives100 : List GapRepresentative := [
  ⟨44, 53, 10, 1, 9, 11, 0⟩,
  ⟨44, 65, 129, 14, 1, 15, 8⟩,
  ⟨44, 71, 48, 5, 0, 10, 9⟩,
  ⟨45, 4, 17, 2, 5, 7, 1⟩
]

theorem ramseyRepresentatives100Valid : ramseyRepresentatives100.all GapRepresentative.valid = true := by
  decide +kernel
