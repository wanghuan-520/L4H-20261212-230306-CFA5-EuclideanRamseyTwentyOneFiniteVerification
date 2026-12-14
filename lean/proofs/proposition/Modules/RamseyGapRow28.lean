import RamseyGapCheck

private def row28Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 9 11 0,
  .rejected 9 11 1,
  .accepted 6 1 9 11 0,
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
  .rejected 0 1 0]

private theorem row28Part0Valid : gapChunkValid 28 0 row28Part0 = true := by
  decide +kernel

private def row28Part32 : List GapCertificate := [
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
  .rejected 7 8 0]

private theorem row28Part32Valid : gapChunkValid 28 32 row28Part32 = true := by
  decide +kernel

private def row28Part64 : List GapCertificate := [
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
  .rejected 7 10 2]

private theorem row28Part64Valid : gapChunkValid 28 64 row28Part64 = true := by
  decide +kernel

private def row28Part96 : List GapCertificate := [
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
  .rejected 6 7 0]

private theorem row28Part96Valid : gapChunkValid 28 96 row28Part96 = true := by
  decide +kernel

private def row28Part128 : List GapCertificate := [
  .rejected 2 4 1,
  .rejected 9 11 0,
  .rejected 0 2 0,
  .rejected 7 9 1,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 0 18 10,
  .accepted 6 1 9 11 1,
  .rejected 9 11 0,
  .rejected 9 11 1,
  .rejected 5 6 0]

private theorem row28Part128Valid : gapChunkValid 28 128 row28Part128 = true := by
  decide +kernel

def ramseyGapRow28 : List GapCertificate :=
  row28Part0 ++ row28Part32 ++ row28Part64 ++ row28Part96 ++ row28Part128

theorem ramseyGapRow28Valid : gapRowValid 28 ramseyGapRow28 = true := by
  unfold ramseyGapRow28
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row28Part0Valid ?_
  refine gapChunk_append row28Part32Valid ?_
  refine gapChunk_append row28Part64Valid ?_
  refine gapChunk_append row28Part96Valid ?_
  exact row28Part128Valid
