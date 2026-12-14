import RamseyGapRepresentatives224

def ramseyRepresentatives228 : List GapRepresentative := [
  ⟨62, 7, 14, 1, 6, 8, 1⟩,
  ⟨62, 9, 68, 5, 9, 11, 1⟩,
  ⟨62, 11, 602, 45, 0, 18, 17⟩,
  ⟨62, 12, 1274, 85, 1, 18, 16⟩
]

theorem ramseyRepresentatives228Valid : ramseyRepresentatives228.all GapRepresentative.valid = true := by
  decide +kernel
