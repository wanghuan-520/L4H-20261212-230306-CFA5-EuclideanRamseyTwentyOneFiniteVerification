import RamseyGapRepresentatives228

def ramseyRepresentatives232 : List GapRepresentative := [
  ⟨62, 71, 502, 35, 3, 10, 2⟩,
  ⟨62, 73, 74, 5, 6, 7, 0⟩,
  ⟨62, 92, 72, 5, 8, 9, 0⟩,
  ⟨62, 99, 208, 15, 1, 13, 7⟩
]

theorem ramseyRepresentatives232Valid : ramseyRepresentatives232.all GapRepresentative.valid = true := by
  decide +kernel
