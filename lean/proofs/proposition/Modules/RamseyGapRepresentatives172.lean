import RamseyGapRepresentatives168

def ramseyRepresentatives172 : List GapRepresentative := [
  ⟨55, 63, 446, 35, 3, 10, 2⟩,
  ⟨55, 81, 177, 14, 2, 16, 6⟩,
  ⟨55, 133, 129, 10, 9, 11, 0⟩,
  ⟨55, 134, 129, 10, 8, 10, 1⟩
]

theorem ramseyRepresentatives172Valid : ramseyRepresentatives172.all GapRepresentative.valid = true := by
  decide +kernel
