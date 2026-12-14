import RamseyGapCheck

private def row59Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .accepted 12 1 5 7 1,
  .rejected 5 7 1,
  .accepted 14 1 6 8 1,
  .accepted 64 5 7 9 1,
  .rejected 9 11 1,
  .accepted 35 3 1 7 4,
  .accepted 64 5 8 9 0,
  .rejected 8 10 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 8 10 1,
  .rejected 9 11 1,
  .rejected 2 4 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 7 9 1,
  .rejected 4 6 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 1 3 1,
  .rejected 7 9 0,
  .rejected 0 1 0]

private theorem row59Part0Valid : gapChunkValid 59 0 row59Part0 = true := by
  decide +kernel

private def row59Part32 : List GapCertificate := [
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 5 7 0,
  .rejected 8 10 0,
  .rejected 0 2 0,
  .rejected 2 4 1,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 4 6 1,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 0 4 3,
  .rejected 4 5 0,
  .rejected 5 6 0,
  .rejected 2 4 1,
  .rejected 3 5 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 4 7 2,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 8 9 0,
  .rejected 7 9 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 8 10 1]

private theorem row59Part32Valid : gapChunkValid 59 32 row59Part32 = true := by
  decide +kernel

private def row59Part64 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .rejected 3 10 2,
  .rejected 5 7 0,
  .rejected 6 7 0,
  .accepted 94 7 0 14 1,
  .rejected 8 10 0,
  .rejected 2 4 1,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 5 7 1,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 7 9 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 0 2 1,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .accepted 183 14 1 15 8,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .accepted 14 1 9 11 0,
  .accepted 66 5 1 11 9]

private theorem row59Part64Valid : gapChunkValid 59 64 row59Part64 = true := by
  decide +kernel

private def row59Part96 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 0 5 3,
  .rejected 6 8 1,
  .rejected 8 10 1,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 8 9 0,
  .rejected 2 4 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .accepted 69 5 8 9 0,
  .rejected 7 11 3,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 3 4 0]

private theorem row59Part96Valid : gapChunkValid 59 96 row59Part96 = true := by
  decide +kernel

private def row59Part128 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 3 10 6,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 1 2 0,
  .rejected 1 2 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 9 10 0,
  .rejected 9 11 1,
  .rejected 3 10 1,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 1 0]

private theorem row59Part128Valid : gapChunkValid 59 128 row59Part128 = true := by
  decide +kernel

private def row59Part160 : List GapCertificate := [
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 5 7 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 7 11 3,
  .accepted 69 5 8 9 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 2 4 1,
  .rejected 8 9 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 8 10 0,
  .rejected 6 8 0]

private theorem row59Part160Valid : gapChunkValid 59 160 row59Part160 = true := by
  decide +kernel

private def row59Part192 : List GapCertificate := [
  .rejected 0 5 2,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .accepted 66 5 1 11 6,
  .accepted 14 1 9 11 1,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .accepted 183 14 1 15 13,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 7 9 1,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 5 7 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 2 4 0,
  .rejected 8 10 1]

private theorem row59Part192Valid : gapChunkValid 59 192 row59Part192 = true := by
  decide +kernel

private def row59Part224 : List GapCertificate := [
  .accepted 94 7 0 14 6,
  .rejected 6 7 0,
  .rejected 5 7 1,
  .rejected 3 10 5,
  .rejected 9 11 1,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 8 10 0,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 7 9 0,
  .rejected 8 9 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 4 7 1,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 3 5 1,
  .rejected 2 4 0,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 0 4 3,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 4 6 0,
  .rejected 8 9 0]

private theorem row59Part224Valid : gapChunkValid 59 224 row59Part224 = true := by
  decide +kernel

private def row59Part256 : List GapCertificate := [
  .rejected 2 3 0,
  .rejected 2 4 0,
  .rejected 0 2 0,
  .rejected 8 10 0,
  .rejected 5 7 1,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 1 3 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 4 6 1,
  .rejected 7 9 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 2 4 1,
  .rejected 9 11 0,
  .rejected 8 10 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 8 10 1,
  .accepted 64 5 8 9 0,
  .accepted 35 3 1 7 5,
  .rejected 9 11 0,
  .accepted 64 5 7 9 0]

private theorem row59Part256Valid : gapChunkValid 59 256 row59Part256 = true := by
  decide +kernel

private def row59Part288 : List GapCertificate := [
  .accepted 14 1 6 8 0,
  .rejected 5 7 0,
  .accepted 12 1 5 7 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 0 1 0]

private theorem row59Part288Valid : gapChunkValid 59 288 row59Part288 = true := by
  decide +kernel

def ramseyGapRow59 : List GapCertificate :=
  row59Part0 ++ row59Part32 ++ row59Part64 ++ row59Part96 ++ row59Part128 ++ row59Part160 ++ row59Part192 ++ row59Part224 ++ row59Part256 ++ row59Part288

theorem ramseyGapRow59Valid : gapRowValid 59 ramseyGapRow59 = true := by
  unfold ramseyGapRow59
  try simp only [List.append_assoc]
  apply gapRow_of_chunk (by simp only [List.length_append]; decide +kernel)
  refine gapChunk_append row59Part0Valid ?_
  refine gapChunk_append row59Part32Valid ?_
  refine gapChunk_append row59Part64Valid ?_
  refine gapChunk_append row59Part96Valid ?_
  refine gapChunk_append row59Part128Valid ?_
  refine gapChunk_append row59Part160Valid ?_
  refine gapChunk_append row59Part192Valid ?_
  refine gapChunk_append row59Part224Valid ?_
  refine gapChunk_append row59Part256Valid ?_
  exact row59Part288Valid
