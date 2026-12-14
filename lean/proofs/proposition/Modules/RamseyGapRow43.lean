import RamseyGapCheck

private def row43Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 7 8 0,
  .rejected 9 11 0,
  .accepted 150 17 0 17 9,
  .accepted 10 1 6 8 1,
  .accepted 142 15 3 15 5,
  .accepted 47 5 9 11 1,
  .accepted 47 5 8 9 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 8 10 1,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 0 2 0,
  .rejected 5 6 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 7 9 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 8 10 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 6 7 0,
  .rejected 2 3 0]

private theorem row43Part0Valid : gapChunkValid 43 0 row43Part0 = true := by
  decide +kernel

private def row43Part32 : List GapCertificate := [
  .rejected 0 2 1,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 3 5 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 3 5 0,
  .rejected 2 4 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 9 11 0,
  .rejected 5 11 5,
  .rejected 6 7 0,
  .rejected 9 11 0,
  .rejected 4 6 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 4 6 0,
  .rejected 3 4 0,
  .rejected 5 6 0,
  .rejected 3 6 2]

private theorem row43Part32Valid : gapChunkValid 43 32 row43Part32 = true := by
  decide +kernel

private def row43Part64 : List GapCertificate := [
  .rejected 8 9 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .accepted 10 1 1 11 9,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 0 5 3,
  .rejected 8 10 1,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 2 4 0,
  .rejected 0 2 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 5 7 1,
  .rejected 2 4 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 5 7 1,
  .rejected 9 10 0,
  .rejected 9 10 0]

private theorem row43Part64Valid : gapChunkValid 43 64 row43Part64 = true := by
  decide +kernel

private def row43Part96 : List GapCertificate := [
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 6 7 0,
  .rejected 4 5 0,
  .rejected 0 2 1,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 9 11 1,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 6 7 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 2 4 1,
  .rejected 5 7 0,
  .rejected 8 9 0]

private theorem row43Part96Valid : gapChunkValid 43 96 row43Part96 = true := by
  decide +kernel

private def row43Part128 : List GapCertificate := [
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 0 2 1,
  .rejected 2 4 1,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 8 10 0,
  .rejected 0 5 2,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .accepted 10 1 1 11 6,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 8 9 0,
  .rejected 3 6 1,
  .rejected 5 6 0,
  .rejected 3 4 0,
  .rejected 4 6 1,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 9 10 0]

private theorem row43Part128Valid : gapChunkValid 43 128 row43Part128 = true := by
  decide +kernel

private def row43Part160 : List GapCertificate := [
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 4 6 1,
  .rejected 9 11 1,
  .rejected 6 7 0,
  .rejected 5 11 4,
  .rejected 9 11 1,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 2 4 1,
  .rejected 3 5 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 3 5 1,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 2 3 0,
  .rejected 6 7 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 8 10 0,
  .rejected 5 6 0,
  .rejected 0 1 0]

private theorem row43Part160Valid : gapChunkValid 43 160 row43Part160 = true := by
  decide +kernel

private def row43Part192 : List GapCertificate := [
  .rejected 4 5 0,
  .rejected 7 9 1,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 5 6 0,
  .rejected 0 2 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 8 10 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .accepted 47 5 8 9 0,
  .accepted 47 5 9 11 0,
  .accepted 142 15 3 15 1,
  .accepted 10 1 6 8 0,
  .accepted 150 17 0 17 8,
  .rejected 9 11 1,
  .rejected 7 8 0,
  .rejected 2 3 0]

private theorem row43Part192Valid : gapChunkValid 43 192 row43Part192 = true := by
  decide +kernel

def ramseyGapRow43 : List GapCertificate :=
  row43Part0 ++ row43Part32 ++ row43Part64 ++ row43Part96 ++ row43Part128 ++ row43Part160 ++ row43Part192

theorem ramseyGapRow43Valid : gapRowValid 43 ramseyGapRow43 = true := by
  unfold ramseyGapRow43
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row43Part0Valid ?_
  refine gapChunk_append row43Part32Valid ?_
  refine gapChunk_append row43Part64Valid ?_
  refine gapChunk_append row43Part96Valid ?_
  refine gapChunk_append row43Part128Valid ?_
  refine gapChunk_append row43Part160Valid ?_
  exact row43Part192Valid
