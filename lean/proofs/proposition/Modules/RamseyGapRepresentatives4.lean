import RamseyGapRepresentatives0

def ramseyRepresentatives4 : List GapRepresentative := [
  ⟨14, 2, 3, 1, 9, 11, 0⟩,
  ⟨17, 2, 4, 1, 6, 8, 1⟩,
  ⟨17, 3, 161, 45, 0, 18, 17⟩,
  ⟨17, 20, 4, 1, 0, 1, 0⟩
]

theorem ramseyRepresentatives4Valid : ramseyRepresentatives4.all GapRepresentative.valid = true := by
  decide +kernel
