import RamseyGapRepresentatives140

def ramseyRepresentatives144 : List GapRepresentative := [
  ⟨52, 7, 56, 5, 7, 9, 1⟩,
  ⟨52, 9, 152, 15, 1, 7, 4⟩,
  ⟨52, 77, 57, 5, 8, 9, 0⟩,
  ⟨52, 83, 176, 15, 1, 13, 7⟩
]

theorem ramseyRepresentatives144Valid : ramseyRepresentatives144.all GapRepresentative.valid = true := by
  decide +kernel
