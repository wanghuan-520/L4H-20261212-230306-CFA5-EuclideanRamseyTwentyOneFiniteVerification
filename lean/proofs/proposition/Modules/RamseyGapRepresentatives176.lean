import RamseyGapRepresentatives172

def ramseyRepresentatives176 : List GapRepresentative := [
  ⟨56, 5, 21, 2, 0, 2, 1⟩,
  ⟨56, 6, 13, 1, 9, 11, 1⟩,
  ⟨56, 9, 64, 5, 9, 11, 1⟩,
  ⟨56, 10, 112, 9, 0, 18, 17⟩
]

theorem ramseyRepresentatives176Valid : ramseyRepresentatives176.all GapRepresentative.valid = true := by
  decide +kernel
