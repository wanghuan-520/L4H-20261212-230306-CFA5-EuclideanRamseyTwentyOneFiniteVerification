import RamseyGapCheck

private def row29Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 9 11 0,
  .accepted 7 1 5 7 1,
  .accepted 32 5 7 9 1,
  .accepted 17 3 1 7 4,
  .rejected 8 10 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 7 9 1,
  .rejected 9 11 1,
  .accepted 7 1 8 9 0,
  .rejected 0 2 0,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 1 8 5,
  .rejected 0 2 0,
  .rejected 2 3 0,
  .rejected 4 6 1,
  .rejected 4 5 0,
  .rejected 4 5 0,
  .rejected 2 4 1,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 7 9 0,
  .rejected 7 9 1,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 8 10 1]

private theorem row29Part0Valid : gapChunkValid 29 0 row29Part0 = true := by
  decide +kernel

private def row29Part32 : List GapCertificate := [
  .rejected 3 4 0,
  .rejected 9 11 0,
  .rejected 5 7 0,
  .accepted 7 1 9 11 0,
  .rejected 0 2 0,
  .rejected 8 10 1,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 4 6 1,
  .rejected 4 5 0,
  .rejected 8 9 0,
  .accepted 33 5 8 9 0,
  .rejected 4 5 0,
  .rejected 9 11 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 6 8 1,
  .rejected 7 9 0,
  .rejected 5 6 0,
  .rejected 2 4 0,
  .rejected 4 6 0,
  .rejected 6 7 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 7 11 3,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 10 0]

private theorem row29Part32Valid : gapChunkValid 29 32 row29Part32 = true := by
  decide +kernel

private def row29Part64 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 4 5 0,
  .accepted 67 10 2 12 1,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .accepted 67 10 2 12 4,
  .rejected 4 5 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 7 11 3,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 6 7 0,
  .rejected 4 6 1,
  .rejected 2 4 1,
  .rejected 5 6 0,
  .rejected 7 9 1,
  .rejected 6 8 0,
  .rejected 9 10 0]

private theorem row29Part64Valid : gapChunkValid 29 64 row29Part64 = true := by
  decide +kernel

private def row29Part96 : List GapCertificate := [
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 9 11 1,
  .rejected 9 11 0,
  .rejected 4 5 0,
  .accepted 33 5 8 9 0,
  .rejected 8 9 0,
  .rejected 4 5 0,
  .rejected 4 6 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 8 10 0,
  .rejected 0 2 1,
  .accepted 7 1 9 11 1,
  .rejected 5 7 1,
  .rejected 9 11 1,
  .rejected 3 4 0,
  .rejected 8 10 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 7 9 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 2 4 0,
  .rejected 4 5 0,
  .rejected 4 5 0,
  .rejected 4 6 0,
  .rejected 2 3 0,
  .rejected 0 2 0]

private theorem row29Part96Valid : gapChunkValid 29 96 row29Part96 = true := by
  decide +kernel

private def row29Part128 : List GapCertificate := [
  .rejected 1 8 2,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 0 2 1,
  .accepted 7 1 8 9 0,
  .rejected 9 11 0,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 8 10 0,
  .accepted 17 3 1 7 5,
  .accepted 32 5 7 9 0,
  .accepted 7 1 5 7 0,
  .rejected 9 11 1,
  .rejected 5 6 0]

private theorem row29Part128Valid : gapChunkValid 29 128 row29Part128 = true := by
  decide +kernel

def ramseyGapRow29 : List GapCertificate :=
  row29Part0 ++ row29Part32 ++ row29Part64 ++ row29Part96 ++ row29Part128

theorem ramseyGapRow29Valid : gapRowValid 29 ramseyGapRow29 = true := by
  unfold ramseyGapRow29
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row29Part0Valid ?_
  refine gapChunk_append row29Part32Valid ?_
  refine gapChunk_append row29Part64Valid ?_
  refine gapChunk_append row29Part96Valid ?_
  exact row29Part128Valid
