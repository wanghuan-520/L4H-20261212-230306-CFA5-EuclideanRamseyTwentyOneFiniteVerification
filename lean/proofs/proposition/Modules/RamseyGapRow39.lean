import RamseyGapCheck

private def row39Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .accepted 9 1 9 11 0,
  .rejected 5 7 1,
  .accepted 33 4 1 5 3,
  .rejected 9 11 1,
  .accepted 133 15 0 18 17,
  .rejected 8 10 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 7 9 1,
  .rejected 0 1 0,
  .rejected 2 4 1,
  .accepted 9 1 0 1 0,
  .rejected 3 5 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 7 9 0,
  .rejected 8 9 0,
  .rejected 8 9 0,
  .rejected 5 7 0,
  .rejected 4 6 0,
  .rejected 5 7 1,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 0 1 0,
  .rejected 3 5 1,
  .rejected 0 1 0,
  .rejected 2 4 1]

private theorem row39Part0Valid : gapChunkValid 39 0 row39Part0 = true := by
  decide +kernel

private def row39Part32 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 8 10 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 3 10 2,
  .rejected 4 5 0,
  .accepted 9 1 9 11 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 5 7 1,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 4 6 1,
  .rejected 6 8 0,
  .rejected 1 2 0,
  .rejected 3 6 2,
  .rejected 8 9 0,
  .rejected 4 5 0,
  .rejected 9 11 1,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .accepted 42 5 7 8 0]

private theorem row39Part32Valid : gapChunkValid 39 32 row39Part32 = true := by
  decide +kernel

private def row39Part64 : List GapCertificate := [
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 8 10 1,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .accepted 9 1 0 3 2,
  .rejected 5 7 1,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 2 3 0,
  .rejected 2 9 2,
  .accepted 9 1 1 4 1]

private theorem row39Part64Valid : gapChunkValid 39 64 row39Part64 = true := by
  decide +kernel

private def row39Part96 : List GapCertificate := [
  .rejected 7 9 1,
  .rejected 5 6 0,
  .rejected 5 6 0,
  .rejected 7 9 0,
  .accepted 9 1 1 4 2,
  .rejected 2 9 5,
  .rejected 2 3 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 5 7 0,
  .accepted 9 1 0 3 1,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 8 10 0,
  .rejected 5 6 0]

private theorem row39Part96Valid : gapChunkValid 39 96 row39Part96 = true := by
  decide +kernel

private def row39Part128 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .accepted 42 5 7 8 0,
  .rejected 9 11 1,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .rejected 4 5 0,
  .rejected 8 9 0,
  .rejected 3 6 1,
  .rejected 1 2 0,
  .rejected 6 8 1,
  .rejected 4 6 0,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 5 7 0,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .accepted 9 1 9 11 1,
  .rejected 4 5 0,
  .rejected 3 10 5,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 8 10 1,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 8 9 0]

private theorem row39Part128Valid : gapChunkValid 39 128 row39Part128 = true := by
  decide +kernel

private def row39Part160 : List GapCertificate := [
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 2 4 0,
  .rejected 0 1 0,
  .rejected 3 5 0,
  .rejected 0 1 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 5 7 0,
  .rejected 4 6 0,
  .rejected 5 7 1,
  .rejected 8 9 0,
  .rejected 8 9 0,
  .rejected 7 9 1,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 3 5 0,
  .accepted 9 1 0 1 0,
  .rejected 2 4 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 8 10 0,
  .accepted 133 15 0 18 10,
  .rejected 9 11 0,
  .accepted 33 4 1 5 3,
  .rejected 5 7 0]

private theorem row39Part160Valid : gapChunkValid 39 160 row39Part160 = true := by
  decide +kernel

private def row39Part192 : List GapCertificate := [
  .accepted 9 1 9 11 1,
  .rejected 8 9 0,
  .rejected 3 4 0]

private theorem row39Part192Valid : gapChunkValid 39 192 row39Part192 = true := by
  decide +kernel

def ramseyGapRow39 : List GapCertificate :=
  row39Part0 ++ row39Part32 ++ row39Part64 ++ row39Part96 ++ row39Part128 ++ row39Part160 ++ row39Part192

theorem ramseyGapRow39Valid : gapRowValid 39 ramseyGapRow39 = true := by
  unfold ramseyGapRow39
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row39Part0Valid ?_
  refine gapChunk_append row39Part32Valid ?_
  refine gapChunk_append row39Part64Valid ?_
  refine gapChunk_append row39Part96Valid ?_
  refine gapChunk_append row39Part128Valid ?_
  refine gapChunk_append row39Part160Valid ?_
  exact row39Part192Valid
