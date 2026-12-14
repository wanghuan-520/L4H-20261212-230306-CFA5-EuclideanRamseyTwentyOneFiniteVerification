import RamseyGapRepresentatives136

def ramseyRepresentatives140 : List GapRepresentative := [
  ⟨51, 5, 12, 1, 0, 3, 1⟩,
  ⟨51, 7, 56, 5, 7, 9, 1⟩,
  ⟨51, 82, 58, 5, 1, 11, 9⟩,
  ⟨52, 5, 198, 17, 0, 17, 9⟩
]

theorem ramseyRepresentatives140Valid : ramseyRepresentatives140.all GapRepresentative.valid = true := by
  decide +kernel
