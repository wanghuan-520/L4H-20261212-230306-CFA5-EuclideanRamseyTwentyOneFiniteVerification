import RamseyGapRepresentatives256

def ramseyRepresentatives260 : List GapRepresentative := [
  ⟨65, 75, 110, 7, 3, 10, 2⟩,
  ⟨65, 96, 96, 7, 1, 15, 8⟩,
  ⟨65, 157, 74, 5, 2, 12, 1⟩
]

theorem ramseyRepresentatives260Valid : ramseyRepresentatives260.all GapRepresentative.valid = true := by
  decide +kernel
