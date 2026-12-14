import RamseyGapRepresentatives112

def ramseyRepresentatives116 : List GapRepresentative := [
  ⟨47, 8, 139, 15, 1, 7, 4⟩,
  ⟨47, 9, 923, 85, 1, 18, 16⟩,
  ⟨47, 18, 11, 1, 8, 9, 0⟩,
  ⟨47, 75, 32, 3, 1, 13, 7⟩
]

theorem ramseyRepresentatives116Valid : ramseyRepresentatives116.all GapRepresentative.valid = true := by
  decide +kernel
