import RamseyGapRepresentatives52

def ramseyRepresentatives56 : List GapRepresentative := [
  ⟨35, 3, 7, 1, 5, 7, 1⟩,
  ⟨35, 4, 8, 1, 6, 8, 1⟩,
  ⟨35, 6, 103, 15, 1, 7, 4⟩,
  ⟨36, 5, 8, 1, 0, 4, 1⟩
]

theorem ramseyRepresentatives56Valid : ramseyRepresentatives56.all GapRepresentative.valid = true := by
  decide +kernel
