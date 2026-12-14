import RamseyGapRepresentatives116

def ramseyRepresentatives120 : List GapRepresentative := [
  ⟨47, 76, 54, 5, 9, 10, 0⟩,
  ⟨48, 7, 54, 5, 9, 11, 1⟩,
  ⟨48, 71, 51, 5, 8, 9, 0⟩,
  ⟨48, 116, 54, 5, 0, 6, 1⟩
]

theorem ramseyRepresentatives120Valid : ramseyRepresentatives120.all GapRepresentative.valid = true := by
  decide +kernel
