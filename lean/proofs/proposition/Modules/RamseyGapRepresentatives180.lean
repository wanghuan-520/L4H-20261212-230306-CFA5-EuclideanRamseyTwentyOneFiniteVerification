import RamseyGapRepresentatives176

def ramseyRepresentatives180 : List GapRepresentative := [
  ⟨56, 83, 63, 5, 8, 9, 0⟩,
  ⟨56, 90, 64, 5, 1, 11, 9⟩,
  ⟨57, 5, 11, 1, 0, 3, 1⟩,
  ⟨57, 7, 89, 7, 1, 15, 6⟩
]

theorem ramseyRepresentatives180Valid : ramseyRepresentatives180.all GapRepresentative.valid = true := by
  decide +kernel
