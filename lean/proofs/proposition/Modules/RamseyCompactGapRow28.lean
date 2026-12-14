import RamseyGapRepresentatives

private def compactRow28Part0 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 9 11 0,
  .rejected 9 11 1,
  .byReference 6 1 4,
  .rejected 0 18 17,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 7 9 0,
  .rejected 0 2 0,
  .rejected 9 11 0,
  .rejected 2 4 0,
  .rejected 6 7 0,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 8 9 0,
  .rejected 8 10 0,
  .rejected 2 4 1,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 7 9 0,
  .rejected 7 9 1,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 0 2 0,
  .rejected 0 1 0
]

private theorem compactRow28Part0Valid : compactGapChunkValid ramseyRepresentatives 28 0 compactRow28Part0 = true := by
  decide +kernel

private def compactRow28Part32 : List CompactGapCertificate := [
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 5 7 1,
  .rejected 7 8 0,
  .rejected 2 3 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 3 6 2,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 7 10 1,
  .rejected 6 7 0,
  .rejected 1 2 0,
  .rejected 8 9 0,
  .rejected 5 8 1,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 5 7 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 5 7 1,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 7 8 0
]

private theorem compactRow28Part32Valid : compactGapChunkValid ramseyRepresentatives 28 32 compactRow28Part32 = true := by
  decide +kernel

private def compactRow28Part64 : List CompactGapCertificate := [
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 5 7 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 5 8 2,
  .rejected 8 9 0,
  .rejected 1 2 0,
  .rejected 6 7 0,
  .rejected 7 10 2
]

private theorem compactRow28Part64Valid : compactGapChunkValid ramseyRepresentatives 28 64 compactRow28Part64 = true := by
  decide +kernel

private def compactRow28Part96 : List CompactGapCertificate := [
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 3 6 1,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 2 3 0,
  .rejected 7 8 0,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 5 7 1,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 7 9 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 2 4 0,
  .rejected 8 10 0,
  .rejected 8 9 0,
  .rejected 4 5 0,
  .rejected 0 2 0,
  .rejected 6 7 0
]

private theorem compactRow28Part96Valid : compactGapChunkValid ramseyRepresentatives 28 96 compactRow28Part96 = true := by
  decide +kernel

private def compactRow28Part128 : List CompactGapCertificate := [
  .rejected 2 4 1,
  .rejected 9 11 0,
  .rejected 0 2 0,
  .rejected 7 9 1,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 0 18 10,
  .byReference 6 1 4,
  .rejected 9 11 0,
  .rejected 9 11 1,
  .rejected 5 6 0
]

private theorem compactRow28Part128Valid : compactGapChunkValid ramseyRepresentatives 28 128 compactRow28Part128 = true := by
  decide +kernel

def ramseyCompactGapRow28 : List CompactGapCertificate :=
  compactRow28Part0 ++ compactRow28Part32 ++ compactRow28Part64 ++ compactRow28Part96 ++ compactRow28Part128

theorem ramseyCompactGapRow28Valid : compactGapRowValid ramseyRepresentatives 28 ramseyCompactGapRow28 = true := by
  unfold ramseyCompactGapRow28
  try simp only [List.append_assoc]
  apply compactGapRow_of_chunk rfl
  refine compactGapChunk_append compactRow28Part0Valid ?_
  refine compactGapChunk_append compactRow28Part32Valid ?_
  refine compactGapChunk_append compactRow28Part64Valid ?_
  refine compactGapChunk_append compactRow28Part96Valid ?_
  exact compactRow28Part128Valid
