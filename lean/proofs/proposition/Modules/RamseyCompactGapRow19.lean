import RamseyGapRepresentatives

private def compactRow19Part0 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 5 7 1,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 0 2 1,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 5 7 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 0 3 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 10 0
]

private theorem compactRow19Part0Valid : compactGapChunkValid ramseyRepresentatives 19 0 compactRow19Part0 = true := by
  decide +kernel

private def compactRow19Part32 : List CompactGapCertificate := [
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 0 2 1,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 9 11 1,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 4 5 0
]

private theorem compactRow19Part32Valid : compactGapChunkValid ramseyRepresentatives 19 32 compactRow19Part32 = true := by
  decide +kernel

private def compactRow19Part64 : List CompactGapCertificate := [
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 3 2,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 5 7 1,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 0 2 1,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 5 7 0,
  .rejected 8 9 0
]

private theorem compactRow19Part64Valid : compactGapChunkValid ramseyRepresentatives 19 64 compactRow19Part64 = true := by
  decide +kernel

def ramseyCompactGapRow19 : List CompactGapCertificate :=
  compactRow19Part0 ++ compactRow19Part32 ++ compactRow19Part64

theorem ramseyCompactGapRow19Valid : compactGapRowValid ramseyRepresentatives 19 ramseyCompactGapRow19 = true := by
  unfold ramseyCompactGapRow19
  try simp only [List.append_assoc]
  apply compactGapRow_of_chunk rfl
  refine compactGapChunk_append compactRow19Part0Valid ?_
  refine compactGapChunk_append compactRow19Part32Valid ?_
  exact compactRow19Part64Valid
