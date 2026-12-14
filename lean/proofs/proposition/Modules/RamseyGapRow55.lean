import RamseyGapCheck

private def row55Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .accepted 75 7 0 14 5,
  .accepted 25 2 9 11 1,
  .accepted 233 20 1 5 3,
  .accepted 61 5 9 11 1,
  .accepted 59 5 9 11 1,
  .accepted 13 1 8 9 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 7 9 1,
  .rejected 8 10 1,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .accepted 13 1 8 9 0,
  .rejected 9 11 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 1 3 1,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 8 9 0]

private theorem row55Part0Valid : gapChunkValid 55 0 row55Part0 = true := by
  decide +kernel

private def row55Part32 : List GapCertificate := [
  .rejected 5 6 0,
  .rejected 4 6 0,
  .rejected 0 2 0,
  .rejected 1 3 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 4 6 1,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 0 4 3,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 8 9 0,
  .rejected 7 9 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 6 8 0,
  .rejected 4 5 0,
  .rejected 1 3 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .accepted 446 35 3 10 2]

private theorem row55Part32Valid : gapChunkValid 55 32 row55Part32 = true := by
  decide +kernel

private def row55Part64 : List GapCertificate := [
  .rejected 5 11 5,
  .rejected 6 7 0,
  .rejected 7 9 1,
  .rejected 8 10 0,
  .rejected 4 6 0,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 7 9 0,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 7 9 0,
  .rejected 3 4 0,
  .rejected 1 2 0,
  .rejected 8 9 0,
  .accepted 177 14 2 16 6,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 10 1,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 7 9 1,
  .rejected 9 10 0]

private theorem row55Part64Valid : gapChunkValid 55 64 row55Part64 = true := by
  decide +kernel

private def row55Part96 : List GapCertificate := [
  .rejected 0 5 3,
  .rejected 6 8 1,
  .rejected 7 9 1,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 6 8 1,
  .rejected 0 2 0,
  .rejected 5 7 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 3 9 2,
  .rejected 5 7 1,
  .rejected 2 4 0,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 5 7 1,
  .rejected 9 10 0,
  .rejected 4 6 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 1 0]

private theorem row55Part96Valid : gapChunkValid 55 96 row55Part96 = true := by
  decide +kernel

private def row55Part128 : List GapCertificate := [
  .rejected 3 4 0,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .accepted 129 10 9 11 0,
  .accepted 129 10 8 10 1,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 1 2 0,
  .rejected 1 2 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .accepted 129 10 8 10 0,
  .accepted 129 10 9 11 1,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 5 7 0,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 4 6 1,
  .rejected 9 10 0,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 5 6 0]

private theorem row55Part128Valid : gapChunkValid 55 128 row55Part128 = true := by
  decide +kernel

private def row55Part160 : List GapCertificate := [
  .rejected 2 4 1,
  .rejected 5 7 0,
  .rejected 3 9 1,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 5 7 1,
  .rejected 0 2 0,
  .rejected 6 8 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 7 9 0,
  .rejected 6 8 0,
  .rejected 0 5 2,
  .rejected 9 10 0,
  .rejected 7 9 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 8 10 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .rejected 9 10 0]

private theorem row55Part160Valid : gapChunkValid 55 160 row55Part160 = true := by
  decide +kernel

private def row55Part192 : List GapCertificate := [
  .rejected 5 6 0,
  .rejected 7 8 0,
  .accepted 177 14 2 16 1,
  .rejected 8 9 0,
  .rejected 1 2 0,
  .rejected 3 4 0,
  .rejected 7 9 1,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 7 9 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 4 6 1,
  .rejected 8 10 1,
  .rejected 7 9 0,
  .rejected 6 7 0,
  .rejected 5 11 4,
  .accepted 446 35 3 10 5,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 1 3 0,
  .rejected 4 5 0,
  .rejected 6 8 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 7 9 0,
  .rejected 8 9 0]

private theorem row55Part192Valid : gapChunkValid 55 192 row55Part192 = true := by
  decide +kernel

private def row55Part224 : List GapCertificate := [
  .rejected 7 9 1,
  .rejected 0 1 0,
  .rejected 0 2 1,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 0 4 3,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 4 6 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 1 3 1,
  .rejected 0 2 0,
  .rejected 4 6 1,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 1 3 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 9 11 0,
  .accepted 13 1 8 9 0,
  .rejected 9 10 0]

private theorem row55Part224Valid : gapChunkValid 55 224 row55Part224 = true := by
  decide +kernel

private def row55Part256 : List GapCertificate := [
  .rejected 9 11 0,
  .rejected 8 10 0,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .accepted 13 1 8 9 0,
  .accepted 59 5 9 11 0,
  .accepted 61 5 9 11 0,
  .accepted 233 20 1 5 3,
  .accepted 25 2 9 11 0,
  .accepted 75 7 0 14 2,
  .rejected 9 11 1,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 0 1 0]

private theorem row55Part256Valid : gapChunkValid 55 256 row55Part256 = true := by
  decide +kernel

def ramseyGapRow55 : List GapCertificate :=
  row55Part0 ++ row55Part32 ++ row55Part64 ++ row55Part96 ++ row55Part128 ++ row55Part160 ++ row55Part192 ++ row55Part224 ++ row55Part256

theorem ramseyGapRow55Valid : gapRowValid 55 ramseyGapRow55 = true := by
  unfold ramseyGapRow55
  try simp only [List.append_assoc]
  apply gapRow_of_chunk (by simp only [List.length_append]; decide +kernel)
  refine gapChunk_append row55Part0Valid ?_
  refine gapChunk_append row55Part32Valid ?_
  refine gapChunk_append row55Part64Valid ?_
  refine gapChunk_append row55Part96Valid ?_
  refine gapChunk_append row55Part128Valid ?_
  refine gapChunk_append row55Part160Valid ?_
  refine gapChunk_append row55Part192Valid ?_
  refine gapChunk_append row55Part224Valid ?_
  exact row55Part256Valid
