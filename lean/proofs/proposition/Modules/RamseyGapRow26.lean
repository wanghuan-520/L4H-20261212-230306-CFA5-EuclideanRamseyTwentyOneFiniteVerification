import RamseyGapCheck

private def row26Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 6 7 0,
  .accepted 6 1 9 11 0,
  .accepted 6 1 6 8 1,
  .rejected 9 11 1,
  .rejected 1 18 16,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 7 9 1,
  .rejected 9 11 1,
  .accepted 6 1 0 1 0,
  .rejected 4 6 0,
  .rejected 6 7 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 6 7 0,
  .rejected 4 6 0,
  .rejected 8 9 0,
  .rejected 8 10 1,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 8 10 0,
  .rejected 0 1 0,
  .rejected 3 10 2,
  .rejected 2 3 0]

private theorem row26Part0Valid : gapChunkValid 26 0 row26Part0 = true := by
  decide +kernel

private def row26Part32 : List GapCertificate := [
  .rejected 6 8 1,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 4 6 1,
  .rejected 0 1 0,
  .rejected 3 6 2,
  .rejected 0 1 0,
  .rejected 9 11 1,
  .rejected 0 1 0,
  .accepted 28 5 7 8 0,
  .rejected 2 3 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 1 3 1,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 5 7 1,
  .rejected 5 6 0,
  .rejected 3 4 0,
  .rejected 5 7 0,
  .rejected 3 4 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 2 3 0,
  .rejected 9 11 0]

private theorem row26Part32Valid : gapChunkValid 26 32 row26Part32 = true := by
  decide +kernel

private def row26Part64 : List GapCertificate := [
  .rejected 7 9 1,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 9 11 1,
  .rejected 2 3 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 3 4 0,
  .rejected 5 7 1,
  .rejected 3 4 0,
  .rejected 5 6 0,
  .rejected 5 7 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 1 3 0,
  .rejected 8 9 0,
  .rejected 2 3 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 2 3 0,
  .accepted 28 5 7 8 0,
  .rejected 0 1 0,
  .rejected 9 11 0,
  .rejected 0 1 0,
  .rejected 3 6 1,
  .rejected 0 1 0,
  .rejected 4 6 0,
  .rejected 7 8 0]

private theorem row26Part64Valid : gapChunkValid 26 64 row26Part64 = true := by
  decide +kernel

private def row26Part96 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 6 8 0,
  .rejected 2 3 0,
  .rejected 3 10 5,
  .rejected 0 1 0,
  .rejected 8 10 1,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 8 10 0,
  .rejected 8 9 0,
  .rejected 4 6 1,
  .rejected 6 7 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 4 6 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 6 7 0,
  .rejected 4 6 1,
  .accepted 6 1 0 1 0,
  .rejected 9 11 0,
  .rejected 7 9 0,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 1 18 1,
  .rejected 9 11 0,
  .accepted 6 1 6 8 0]

private theorem row26Part96Valid : gapChunkValid 26 96 row26Part96 = true := by
  decide +kernel

private def row26Part128 : List GapCertificate := [
  .accepted 6 1 9 11 1,
  .rejected 6 7 0]

private theorem row26Part128Valid : gapChunkValid 26 128 row26Part128 = true := by
  decide +kernel

def ramseyGapRow26 : List GapCertificate :=
  row26Part0 ++ row26Part32 ++ row26Part64 ++ row26Part96 ++ row26Part128

theorem ramseyGapRow26Valid : gapRowValid 26 ramseyGapRow26 = true := by
  unfold ramseyGapRow26
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row26Part0Valid ?_
  refine gapChunk_append row26Part32Valid ?_
  refine gapChunk_append row26Part64Valid ?_
  refine gapChunk_append row26Part96Valid ?_
  exact row26Part128Valid
