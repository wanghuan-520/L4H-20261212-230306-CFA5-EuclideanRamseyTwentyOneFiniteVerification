import RamseyGapRepresentatives60

def ramseyRepresentatives64 : List GapRepresentative := [
  ⟨37, 7, 689, 85, 1, 18, 16⟩,
  ⟨37, 14, 9, 1, 9, 10, 0⟩,
  ⟨37, 55, 9, 1, 8, 9, 0⟩,
  ⟨37, 59, 128, 15, 1, 13, 7⟩
]

theorem ramseyRepresentatives64Valid : ramseyRepresentatives64.all GapRepresentative.valid = true := by
  decide +kernel
