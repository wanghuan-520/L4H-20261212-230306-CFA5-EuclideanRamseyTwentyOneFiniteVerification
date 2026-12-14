import RamseyGapCheck

private def row60Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .accepted 25 2 0 6 2,
  .rejected 6 8 1,
  .accepted 14 1 6 8 1,
  .accepted 64 5 7 9 1,
  .rejected 9 11 1,
  .accepted 12 1 0 3 2,
  .accepted 69 5 8 9 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 8 10 1,
  .rejected 0 1 0,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .accepted 14 1 8 9 0,
  .rejected 9 11 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 7 8 0]

private theorem row60Part0Valid : gapChunkValid 60 0 row60Part0 = true := by
  decide +kernel

private def row60Part32 : List GapCertificate := [
  .rejected 4 5 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 4 5 0,
  .rejected 4 6 0,
  .rejected 4 6 0,
  .rejected 1 3 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 4 6 0,
  .rejected 7 8 0,
  .rejected 2 3 0,
  .rejected 7 9 0,
  .rejected 5 6 0,
  .rejected 7 9 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 6 8 1,
  .rejected 9 10 0]

private theorem row60Part32Valid : gapChunkValid 60 32 row60Part32 = true := by
  decide +kernel

private def row60Part64 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 1 2 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 0 4 1,
  .rejected 5 7 0,
  .rejected 6 7 0,
  .rejected 7 9 1,
  .rejected 8 10 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 5 7 1,
  .rejected 9 10 0,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 7 9 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 3 6 2,
  .accepted 69 5 8 9 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 7 9 1,
  .rejected 8 9 0,
  .rejected 2 4 0]

private theorem row60Part64Valid : gapChunkValid 60 64 row60Part64 = true := by
  decide +kernel

private def row60Part96 : List GapCertificate := [
  .rejected 8 10 1,
  .accepted 68 5 9 10 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 0 6 2,
  .rejected 8 10 1,
  .rejected 1 3 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 6 8 1,
  .rejected 0 2 1,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 2 3 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 7 11 3,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 4 5 0]

private theorem row60Part96Valid : gapChunkValid 60 96 row60Part96 = true := by
  decide +kernel

private def row60Part128 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 5 7 1,
  .rejected 9 10 0,
  .rejected 4 6 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 1 2 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 1 2 0,
  .rejected 7 9 1,
  .accepted 27 2 0 6 1,
  .rejected 9 11 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 9 11 1,
  .accepted 27 2 0 6 2,
  .rejected 7 9 0,
  .rejected 1 2 0,
  .rejected 6 7 0,
  .rejected 6 7 0]

private theorem row60Part128Valid : gapChunkValid 60 128 row60Part128 = true := by
  decide +kernel

private def row60Part160 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 1 2 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 4 6 1,
  .rejected 9 10 0,
  .rejected 5 7 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 7 11 3,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 2 3 0,
  .rejected 7 8 0,
  .rejected 0 2 1,
  .rejected 0 2 0,
  .rejected 6 8 0,
  .rejected 4 5 0,
  .rejected 0 1 0]

private theorem row60Part160Valid : gapChunkValid 60 160 row60Part160 = true := by
  decide +kernel

private def row60Part192 : List GapCertificate := [
  .rejected 6 8 1,
  .rejected 1 3 1,
  .rejected 8 10 0,
  .rejected 0 6 1,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .accepted 68 5 9 10 0,
  .rejected 8 10 0,
  .rejected 2 4 1,
  .rejected 8 9 0,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .accepted 69 5 8 9 0,
  .rejected 3 6 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 7 9 1,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 9 10 0,
  .rejected 5 7 0]

private theorem row60Part192Valid : gapChunkValid 60 192 row60Part192 = true := by
  decide +kernel

private def row60Part224 : List GapCertificate := [
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 8 10 1,
  .rejected 7 9 0,
  .rejected 6 7 0,
  .rejected 5 7 1,
  .rejected 0 4 1,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 1 2 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 7 9 0,
  .rejected 5 6 0,
  .rejected 7 9 0,
  .rejected 2 3 0,
  .rejected 7 8 0,
  .rejected 4 6 1,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 8 9 0]

private theorem row60Part224Valid : gapChunkValid 60 224 row60Part224 = true := by
  decide +kernel

private def row60Part256 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 1 3 1,
  .rejected 4 6 0,
  .rejected 4 6 1,
  .rejected 4 5 0,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 4 5 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 9 11 0,
  .accepted 14 1 8 9 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 0 1 0,
  .rejected 8 10 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 9 10 0]

private theorem row60Part256Valid : gapChunkValid 60 256 row60Part256 = true := by
  decide +kernel

private def row60Part288 : List GapCertificate := [
  .rejected 8 10 1,
  .accepted 69 5 8 9 0,
  .accepted 12 1 0 3 1,
  .rejected 9 11 0,
  .accepted 64 5 7 9 0,
  .accepted 14 1 6 8 0,
  .rejected 6 8 0,
  .accepted 25 2 0 6 1,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 0 1 0]

private theorem row60Part288Valid : gapChunkValid 60 288 row60Part288 = true := by
  decide +kernel

def ramseyGapRow60 : List GapCertificate :=
  row60Part0 ++ row60Part32 ++ row60Part64 ++ row60Part96 ++ row60Part128 ++ row60Part160 ++ row60Part192 ++ row60Part224 ++ row60Part256 ++ row60Part288

theorem ramseyGapRow60Valid : gapRowValid 60 ramseyGapRow60 = true := by
  unfold ramseyGapRow60
  try simp only [List.append_assoc]
  apply gapRow_of_chunk (by simp only [List.length_append]; decide +kernel)
  refine gapChunk_append row60Part0Valid ?_
  refine gapChunk_append row60Part32Valid ?_
  refine gapChunk_append row60Part64Valid ?_
  refine gapChunk_append row60Part96Valid ?_
  refine gapChunk_append row60Part128Valid ?_
  refine gapChunk_append row60Part160Valid ?_
  refine gapChunk_append row60Part192Valid ?_
  refine gapChunk_append row60Part224Valid ?_
  refine gapChunk_append row60Part256Valid ?_
  exact row60Part288Valid
