import RamseyGapCheck

private def row56Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .accepted 21 2 0 2 1,
  .accepted 13 1 9 11 1,
  .accepted 12 1 1 15 6,
  .accepted 12 1 9 11 0,
  .accepted 64 5 9 11 1,
  .accepted 112 9 0 18 17,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 8 10 1,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 3 5 0,
  .rejected 4 6 0,
  .rejected 5 6 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 4 5 0,
  .rejected 0 1 0]

private theorem row56Part0Valid : gapChunkValid 56 0 row56Part0 = true := by
  decide +kernel

private def row56Part32 : List GapCertificate := [
  .rejected 8 9 0,
  .rejected 5 7 0,
  .rejected 8 10 0,
  .rejected 0 2 0,
  .rejected 2 4 1,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 2 5 2,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 8 9 0,
  .rejected 7 9 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 8 9 0]

private theorem row56Part32Valid : gapChunkValid 56 32 row56Part32 = true := by
  decide +kernel

private def row56Part64 : List GapCertificate := [
  .accepted 64 5 0 5 1,
  .rejected 8 10 1,
  .rejected 4 5 0,
  .rejected 7 9 1,
  .rejected 9 11 0,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 5 7 1,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 7 9 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 4 6 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 3 6 2,
  .accepted 63 5 8 9 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 7 9 1,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .accepted 64 5 1 11 9,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 7 8 0]

private theorem row56Part64Valid : gapChunkValid 56 64 row56Part64 = true := by
  decide +kernel

private def row56Part96 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 5 8 1,
  .rejected 8 10 1,
  .rejected 0 2 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 6 8 1,
  .rejected 0 2 0,
  .rejected 4 6 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 3 9 2,
  .rejected 5 7 1,
  .rejected 0 2 1,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 9 10 0,
  .rejected 5 7 0,
  .rejected 3 4 0,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 1 2 0]

private theorem row56Part96Valid : gapChunkValid 56 96 row56Part96 = true := by
  decide +kernel

private def row56Part128 : List GapCertificate := [
  .rejected 0 2 1,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 2 12 1,
  .rejected 9 11 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 9 11 1,
  .rejected 2 12 4,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 1 2 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 3 4 0,
  .rejected 5 7 1,
  .rejected 9 10 0,
  .rejected 4 6 0]

private theorem row56Part128Valid : gapChunkValid 56 128 row56Part128 = true := by
  decide +kernel

private def row56Part160 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 0 2 0,
  .rejected 5 7 0,
  .rejected 3 9 1,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 4 6 1,
  .rejected 0 2 0,
  .rejected 6 8 0,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 0 2 0,
  .rejected 8 10 0,
  .rejected 5 8 2,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .accepted 64 5 1 11 6,
  .rejected 9 11 1]

private theorem row56Part160Valid : gapChunkValid 56 160 row56Part160 = true := by
  decide +kernel

private def row56Part192 : List GapCertificate := [
  .rejected 8 9 0,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .accepted 63 5 8 9 0,
  .rejected 3 6 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 4 6 1,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 7 9 1,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 5 7 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 5 7 1,
  .rejected 9 11 1,
  .rejected 7 9 0,
  .rejected 4 5 0,
  .rejected 8 10 0,
  .accepted 64 5 0 5 2,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 8 9 0]

private theorem row56Part192Valid : gapChunkValid 56 192 row56Part192 = true := by
  decide +kernel

private def row56Part224 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 7 9 0,
  .rejected 8 9 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 2 5 1,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 2 3 0,
  .rejected 2 4 0,
  .rejected 0 2 0,
  .rejected 8 10 0,
  .rejected 5 7 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 5 6 0]

private theorem row56Part224Valid : gapChunkValid 56 224 row56Part224 = true := by
  decide +kernel

private def row56Part256 : List GapCertificate := [
  .rejected 4 6 1,
  .rejected 3 5 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 8 10 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .accepted 112 9 0 18 10,
  .accepted 64 5 9 11 0,
  .accepted 12 1 9 11 1,
  .accepted 12 1 1 15 1,
  .accepted 13 1 9 11 0,
  .accepted 21 2 0 2 0,
  .rejected 9 11 1,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 0 1 0]

private theorem row56Part256Valid : gapChunkValid 56 256 row56Part256 = true := by
  decide +kernel

def ramseyGapRow56 : List GapCertificate :=
  row56Part0 ++ row56Part32 ++ row56Part64 ++ row56Part96 ++ row56Part128 ++ row56Part160 ++ row56Part192 ++ row56Part224 ++ row56Part256

theorem ramseyGapRow56Valid : gapRowValid 56 ramseyGapRow56 = true := by
  unfold ramseyGapRow56
  try simp only [List.append_assoc]
  apply gapRow_of_chunk (by simp only [List.length_append]; decide +kernel)
  refine gapChunk_append row56Part0Valid ?_
  refine gapChunk_append row56Part32Valid ?_
  refine gapChunk_append row56Part64Valid ?_
  refine gapChunk_append row56Part96Valid ?_
  refine gapChunk_append row56Part128Valid ?_
  refine gapChunk_append row56Part160Valid ?_
  refine gapChunk_append row56Part192Valid ?_
  refine gapChunk_append row56Part224Valid ?_
  exact row56Part256Valid
