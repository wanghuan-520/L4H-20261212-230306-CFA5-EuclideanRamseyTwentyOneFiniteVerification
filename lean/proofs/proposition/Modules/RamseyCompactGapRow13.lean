import RamseyGapRepresentatives

private def compactRow13Part0 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .byReference 3 1 1,
  .rejected 9 11 1,
  .rejected 6 7 0,
  .rejected 7 9 1,
  .byReference 3 1 2,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 4 6 0,
  .rejected 4 6 1,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 10 0,
  .rejected 3 10 2,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 3 6 2,
  .rejected 9 11 1,
  .byReference 14 5 3,
  .rejected 7 8 0,
  .rejected 8 10 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 5 7 1,
  .rejected 3 4 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 2 3 0
]

private theorem compactRow13Part0Valid : compactGapChunkValid ramseyRepresentatives 13 0 compactRow13Part0 = true := by
  decide +kernel

private def compactRow13Part32 : List CompactGapCertificate := [
  .rejected 7 9 1,
  .rejected 7 9 0,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 3 4 0,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 8 10 0,
  .rejected 7 8 0,
  .byReference 14 5 3,
  .rejected 9 11 0,
  .rejected 3 6 1,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 3 10 5,
  .rejected 8 10 1,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 4 6 0,
  .rejected 4 6 0,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .byReference 3 1 2,
  .rejected 7 9 0,
  .rejected 6 7 0,
  .rejected 9 11 0
]

private theorem compactRow13Part32Valid : compactGapChunkValid ramseyRepresentatives 13 32 compactRow13Part32 = true := by
  decide +kernel

private def compactRow13Part64 : List CompactGapCertificate := [
  .byReference 3 1 1
]

private theorem compactRow13Part64Valid : compactGapChunkValid ramseyRepresentatives 13 64 compactRow13Part64 = true := by
  decide +kernel

def ramseyCompactGapRow13 : List CompactGapCertificate :=
  compactRow13Part0 ++ compactRow13Part32 ++ compactRow13Part64

theorem ramseyCompactGapRow13Valid : compactGapRowValid ramseyRepresentatives 13 ramseyCompactGapRow13 = true := by
  unfold ramseyCompactGapRow13
  try simp only [List.append_assoc]
  apply compactGapRow_of_chunk rfl
  refine compactGapChunk_append compactRow13Part0Valid ?_
  refine compactGapChunk_append compactRow13Part32Valid ?_
  exact compactRow13Part64Valid
