import RamseyGapRepresentatives

private def compactRow17Part0 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 9 10 0,
  .byReference 4 1 5,
  .byReference 161 45 6,
  .rejected 6 7 0,
  .rejected 9 11 0,
  .rejected 9 11 1,
  .rejected 1 3 0,
  .rejected 4 5 0,
  .rejected 4 5 0,
  .rejected 1 8 5,
  .rejected 2 4 1,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 4 7 2,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 5 6 0,
  .byReference 4 1 7,
  .rejected 4 6 0,
  .rejected 7 9 0,
  .rejected 6 7 0,
  .rejected 4 5 0,
  .rejected 2 16 6,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 5 6 0,
  .rejected 7 9 1,
  .rejected 8 10 1,
  .rejected 5 6 0
]

private theorem compactRow17Part0Valid : compactGapChunkValid ramseyRepresentatives 17 0 compactRow17Part0 = true := by
  decide +kernel

private def compactRow17Part32 : List CompactGapCertificate := [
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 3 8 2,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 7 9 1,
  .byReference 4 1 8,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .byReference 4 1 8,
  .rejected 7 9 0,
  .rejected 0 2 1,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 3 8 3,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 2 1,
  .rejected 5 6 0,
  .rejected 8 10 0,
  .rejected 7 9 0,
  .rejected 5 6 0,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 2 16 1,
  .rejected 4 5 0,
  .rejected 6 7 0,
  .rejected 7 9 1
]

private theorem compactRow17Part32Valid : compactGapChunkValid ramseyRepresentatives 17 32 compactRow17Part32 = true := by
  decide +kernel

private def compactRow17Part64 : List CompactGapCertificate := [
  .rejected 4 6 1,
  .byReference 4 1 7,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 5 7 0,
  .rejected 4 7 1,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 2 4 0,
  .rejected 1 8 2,
  .rejected 4 5 0,
  .rejected 4 5 0,
  .rejected 1 3 1,
  .rejected 9 11 0,
  .rejected 9 11 1,
  .rejected 6 7 0,
  .byReference 161 45 6,
  .byReference 4 1 5,
  .rejected 9 10 0
]

private theorem compactRow17Part64Valid : compactGapChunkValid ramseyRepresentatives 17 64 compactRow17Part64 = true := by
  decide +kernel

def ramseyCompactGapRow17 : List CompactGapCertificate :=
  compactRow17Part0 ++ compactRow17Part32 ++ compactRow17Part64

theorem ramseyCompactGapRow17Valid : compactGapRowValid ramseyRepresentatives 17 ramseyCompactGapRow17 = true := by
  unfold ramseyCompactGapRow17
  try simp only [List.append_assoc]
  apply compactGapRow_of_chunk rfl
  refine compactGapChunk_append compactRow17Part0Valid ?_
  refine compactGapChunk_append compactRow17Part32Valid ?_
  exact compactRow17Part64Valid
