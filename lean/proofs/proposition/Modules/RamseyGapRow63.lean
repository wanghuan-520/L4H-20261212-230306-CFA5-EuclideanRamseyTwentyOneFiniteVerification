import RamseyGapCheck

private def row63Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .accepted 14 1 2 9 3,
  .accepted 234 17 0 17 9,
  .accepted 14 1 0 3 1,
  .accepted 267 20 1 5 3,
  .accepted 27 2 9 11 0,
  .accepted 15 1 9 11 1,
  .accepted 63 5 3 10 6,
  .accepted 1209 85 1 18 16,
  .rejected 8 10 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 8 10 1,
  .rejected 0 1 0,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .accepted 15 1 8 9 0,
  .rejected 9 11 0,
  .rejected 1 3 0,
  .rejected 4 6 0,
  .rejected 5 6 0,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 1 3 1]

private theorem row63Part0Valid : gapChunkValid 63 0 row63Part0 = true := by
  decide +kernel

private def row63Part32 : List GapCertificate := [
  .rejected 7 9 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 1 8 5,
  .rejected 8 10 0,
  .rejected 0 2 0,
  .rejected 1 3 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 4 3,
  .rejected 4 5 0,
  .rejected 3 4 0,
  .rejected 2 4 1,
  .rejected 6 8 1,
  .rejected 6 7 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 0 5 4,
  .rejected 0 2 0,
  .rejected 1 2 0,
  .rejected 8 9 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 0 3 2,
  .rejected 8 9 0,
  .rejected 0 1 0]

private theorem row63Part32Valid : gapChunkValid 63 32 row63Part32 = true := by
  decide +kernel

private def row63Part64 : List GapCertificate := [
  .rejected 8 9 0,
  .rejected 0 3 2,
  .rejected 3 5 0,
  .rejected 4 5 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .accepted 72 5 0 5 1,
  .rejected 2 9 2,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .accepted 15 1 9 11 0,
  .rejected 8 10 0,
  .rejected 2 4 1,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 5 7 1,
  .rejected 9 10 0,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 7 9 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 3 6 2,
  .accepted 27 2 0 10 8,
  .rejected 7 8 0,
  .rejected 5 6 0]

private theorem row63Part64Valid : gapChunkValid 63 64 row63Part64 = true := by
  decide +kernel

private def row63Part96 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 9 11 1,
  .rejected 7 9 0,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .accepted 74 5 1 11 9,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 0 5 3,
  .rejected 6 8 1,
  .rejected 8 9 0,
  .rejected 7 9 0,
  .rejected 1 2 0,
  .rejected 5 6 0,
  .rejected 2 3 0,
  .rejected 6 8 1,
  .rejected 0 2 0,
  .rejected 0 2 1,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 4 5 0]

private theorem row63Part96Valid : gapChunkValid 63 96 row63Part96 = true := by
  decide +kernel

private def row63Part128 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 0 3 1,
  .rejected 0 2 0,
  .rejected 4 6 0,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 5 7 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 0 2 1,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .accepted 147 10 2 12 1,
  .rejected 9 11 0,
  .rejected 8 9 0,
  .rejected 7 9 1,
  .rejected 9 10 0,
  .rejected 1 2 0,
  .rejected 1 2 0,
  .rejected 9 10 0]

private theorem row63Part128Valid : gapChunkValid 63 128 row63Part128 = true := by
  decide +kernel

private def row63Part160 : List GapCertificate := [
  .rejected 7 9 0,
  .rejected 8 9 0,
  .rejected 9 11 1,
  .accepted 147 10 2 12 4,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 5 7 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 5 7 1,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 4 6 1,
  .rejected 0 2 1,
  .rejected 0 3 2,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 4 5 0]

private theorem row63Part160Valid : gapChunkValid 63 160 row63Part160 = true := by
  decide +kernel

private def row63Part192 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 2 0,
  .rejected 6 8 0,
  .rejected 2 3 0,
  .rejected 5 6 0,
  .rejected 1 2 0,
  .rejected 7 9 1,
  .rejected 8 9 0,
  .rejected 6 8 0,
  .rejected 0 5 2,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .accepted 74 5 1 11 6,
  .rejected 9 11 1,
  .rejected 8 9 0,
  .rejected 7 9 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .accepted 27 2 0 10 7,
  .rejected 3 6 1]

private theorem row63Part192Valid : gapChunkValid 63 192 row63Part192 = true := by
  decide +kernel

private def row63Part224 : List GapCertificate := [
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 7 9 1,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 9 10 0,
  .rejected 5 7 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 2 4 0,
  .rejected 8 10 1,
  .accepted 15 1 9 11 1,
  .rejected 0 1 0,
  .rejected 5 7 1,
  .rejected 2 9 5,
  .accepted 72 5 0 5 2,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 4 5 0,
  .rejected 3 5 1,
  .rejected 0 3 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 3 1,
  .rejected 0 1 0]

private theorem row63Part224Valid : gapChunkValid 63 224 row63Part224 = true := by
  decide +kernel

private def row63Part256 : List GapCertificate := [
  .rejected 7 9 0,
  .rejected 8 9 0,
  .rejected 1 2 0,
  .rejected 0 2 1,
  .rejected 0 5 1,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 6 7 0,
  .rejected 6 8 0,
  .rejected 2 4 0,
  .rejected 3 4 0,
  .rejected 4 5 0,
  .rejected 0 4 3,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 1 3 1,
  .rejected 0 2 0,
  .rejected 8 10 1,
  .rejected 1 8 2,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 7 9 1,
  .rejected 1 3 0,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 5 6 0]

private theorem row63Part256Valid : gapChunkValid 63 256 row63Part256 = true := by
  decide +kernel

private def row63Part288 : List GapCertificate := [
  .rejected 4 6 1,
  .rejected 1 3 1,
  .rejected 9 11 0,
  .accepted 15 1 8 9 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 0 1 0,
  .rejected 8 10 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 8 10 0,
  .accepted 1209 85 1 18 1,
  .accepted 63 5 3 10 1,
  .accepted 15 1 9 11 0,
  .accepted 27 2 9 11 1,
  .accepted 267 20 1 5 3,
  .accepted 14 1 0 3 2,
  .accepted 234 17 0 17 8,
  .accepted 14 1 2 9 4,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 0 1 0]

private theorem row63Part288Valid : gapChunkValid 63 288 row63Part288 = true := by
  decide +kernel

def ramseyGapRow63 : List GapCertificate :=
  row63Part0 ++ row63Part32 ++ row63Part64 ++ row63Part96 ++ row63Part128 ++ row63Part160 ++ row63Part192 ++ row63Part224 ++ row63Part256 ++ row63Part288

theorem ramseyGapRow63Valid : gapRowValid 63 ramseyGapRow63 = true := by
  unfold ramseyGapRow63
  try simp only [List.append_assoc]
  apply gapRow_of_chunk (by simp only [List.length_append]; decide +kernel)
  refine gapChunk_append row63Part0Valid ?_
  refine gapChunk_append row63Part32Valid ?_
  refine gapChunk_append row63Part64Valid ?_
  refine gapChunk_append row63Part96Valid ?_
  refine gapChunk_append row63Part128Valid ?_
  refine gapChunk_append row63Part160Valid ?_
  refine gapChunk_append row63Part192Valid ?_
  refine gapChunk_append row63Part224Valid ?_
  refine gapChunk_append row63Part256Valid ?_
  exact row63Part288Valid
