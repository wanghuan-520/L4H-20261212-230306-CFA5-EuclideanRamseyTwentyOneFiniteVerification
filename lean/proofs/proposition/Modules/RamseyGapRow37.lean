import RamseyGapCheck

private def row37Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .accepted 8 1 9 11 1,
  .accepted 17 2 9 11 1,
  .accepted 8 1 7 9 1,
  .accepted 41 5 9 11 1,
  .accepted 689 85 1 18 16,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 8 10 1,
  .rejected 9 11 1,
  .accepted 9 1 9 10 0,
  .rejected 8 10 0,
  .rejected 0 3 2,
  .rejected 2 3 0,
  .rejected 7 8 0,
  .rejected 7 9 0,
  .rejected 8 9 0,
  .rejected 8 9 0,
  .rejected 5 7 0,
  .rejected 0 2 0,
  .rejected 1 3 1,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 5 6 0,
  .rejected 8 10 1,
  .rejected 0 1 0]

private theorem row37Part0Valid : gapChunkValid 37 0 row37Part0 = true := by
  decide +kernel

private def row37Part32 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 8 9 0,
  .rejected 5 7 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 4 5 0,
  .rejected 8 10 0,
  .rejected 0 1 0,
  .rejected 9 11 0,
  .rejected 4 15 2,
  .rejected 0 1 0,
  .rejected 9 11 0,
  .rejected 0 2 0,
  .rejected 6 8 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 3 6 2,
  .accepted 9 1 8 9 0,
  .rejected 4 5 0,
  .rejected 9 11 1,
  .rejected 8 9 0,
  .accepted 128 15 1 13 7,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 6 7 0]

private theorem row37Part32Valid : gapChunkValid 37 32 row37Part32 = true := by
  decide +kernel

private def row37Part64 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 5 8 1,
  .rejected 7 9 1,
  .rejected 1 2 0,
  .rejected 2 3 0,
  .rejected 2 4 0,
  .rejected 5 7 0,
  .rejected 2 3 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .accepted 133 15 3 9 2,
  .rejected 0 2 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 5 7 0,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 7 9 1,
  .rejected 4 5 0,
  .rejected 2 12 1,
  .accepted 9 1 9 11 0,
  .rejected 7 9 1,
  .rejected 5 6 0,
  .rejected 5 6 0,
  .rejected 7 9 0,
  .accepted 9 1 9 11 1]

private theorem row37Part64Valid : gapChunkValid 37 64 row37Part64 = true := by
  decide +kernel

private def row37Part96 : List GapCertificate := [
  .rejected 2 12 4,
  .rejected 4 5 0,
  .rejected 7 9 0,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 5 7 1,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 0 2 0,
  .accepted 133 15 3 9 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 2 3 0,
  .rejected 5 7 1,
  .rejected 2 4 1,
  .rejected 2 3 0,
  .rejected 1 2 0,
  .rejected 7 9 0,
  .rejected 5 8 2,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .accepted 128 15 1 13 11,
  .rejected 8 9 0]

private theorem row37Part96Valid : gapChunkValid 37 96 row37Part96 = true := by
  decide +kernel

private def row37Part128 : List GapCertificate := [
  .rejected 9 11 0,
  .rejected 4 5 0,
  .accepted 9 1 8 9 0,
  .rejected 3 6 1,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 6 8 1,
  .rejected 0 2 0,
  .rejected 9 11 1,
  .rejected 0 1 0,
  .rejected 4 15 2,
  .rejected 9 11 1,
  .rejected 0 1 0,
  .rejected 8 10 1,
  .rejected 4 5 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 5 7 1,
  .rejected 8 9 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 8 10 0,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 3 4 0]

private theorem row37Part128Valid : gapChunkValid 37 128 row37Part128 = true := by
  decide +kernel

private def row37Part160 : List GapCertificate := [
  .rejected 8 9 0,
  .rejected 1 3 0,
  .rejected 0 2 0,
  .rejected 5 7 1,
  .rejected 8 9 0,
  .rejected 8 9 0,
  .rejected 7 9 1,
  .rejected 7 8 0,
  .rejected 2 3 0,
  .rejected 0 3 1,
  .rejected 8 10 1,
  .accepted 9 1 9 10 0,
  .rejected 9 11 0,
  .rejected 8 10 0,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .accepted 689 85 1 18 1,
  .accepted 41 5 9 11 0,
  .accepted 8 1 7 9 0,
  .accepted 17 2 9 11 0,
  .accepted 8 1 9 11 0,
  .rejected 8 9 0,
  .rejected 3 4 0]

private theorem row37Part160Valid : gapChunkValid 37 160 row37Part160 = true := by
  decide +kernel

def ramseyGapRow37 : List GapCertificate :=
  row37Part0 ++ row37Part32 ++ row37Part64 ++ row37Part96 ++ row37Part128 ++ row37Part160

theorem ramseyGapRow37Valid : gapRowValid 37 ramseyGapRow37 = true := by
  unfold ramseyGapRow37
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row37Part0Valid ?_
  refine gapChunk_append row37Part32Valid ?_
  refine gapChunk_append row37Part64Valid ?_
  refine gapChunk_append row37Part96Valid ?_
  refine gapChunk_append row37Part128Valid ?_
  exact row37Part160Valid
