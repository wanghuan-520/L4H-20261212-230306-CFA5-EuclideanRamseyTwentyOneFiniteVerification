import RamseyCoverageBatch1To4
import RamseyCoverageBatch5To8
import RamseyCoverageBatch9To12
import RamseyCoverageBatch13To16
import RamseyCoverageBatch17To20
import RamseyCoverageBatch21To24
import RamseyCoverageBatch25To28
import RamseyCoverageBatch29To32

def ramseyCoverageCodes : ℕ → String
  | 1 => ramseyCoverageCodes1
  | 2 => ramseyCoverageCodes2
  | 3 => ramseyCoverageCodes3
  | 4 => ramseyCoverageCodes4
  | 5 => ramseyCoverageCodes5
  | 6 => ramseyCoverageCodes6
  | 7 => ramseyCoverageCodes7
  | 8 => ramseyCoverageCodes8
  | 9 => ramseyCoverageCodes9
  | 10 => ramseyCoverageCodes10
  | 11 => ramseyCoverageCodes11
  | 12 => ramseyCoverageCodes12
  | 13 => ramseyCoverageCodes13
  | 14 => ramseyCoverageCodes14
  | 15 => ramseyCoverageCodes15
  | 16 => ramseyCoverageCodes16
  | 17 => ramseyCoverageCodes17
  | 18 => ramseyCoverageCodes18
  | 19 => ramseyCoverageCodes19
  | 20 => ramseyCoverageCodes20
  | 21 => ramseyCoverageCodes21
  | 22 => ramseyCoverageCodes22
  | 23 => ramseyCoverageCodes23
  | 24 => ramseyCoverageCodes24
  | 25 => ramseyCoverageCodes25
  | 26 => ramseyCoverageCodes26
  | 27 => ramseyCoverageCodes27
  | 28 => ramseyCoverageCodes28
  | 29 => ramseyCoverageCodes29
  | 30 => ramseyCoverageCodes30
  | 31 => ramseyCoverageCodes31
  | 32 => ramseyCoverageCodes32
  | _ => ""

theorem ramseyCoverageRow_valid (a : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 32) :
    coverageRowValid ramseyCoverageIntervals ramseyCoverageExceptions a (ramseyCoverageCodes a) = true := by
  interval_cases a
  · exact ramseyCoverageRow1
  · exact ramseyCoverageRow2
  · exact ramseyCoverageRow3
  · exact ramseyCoverageRow4
  · exact ramseyCoverageRow5
  · exact ramseyCoverageRow6
  · exact ramseyCoverageRow7
  · exact ramseyCoverageRow8
  · exact ramseyCoverageRow9
  · exact ramseyCoverageRow10
  · exact ramseyCoverageRow11
  · exact ramseyCoverageRow12
  · exact ramseyCoverageRow13
  · exact ramseyCoverageRow14
  · exact ramseyCoverageRow15
  · exact ramseyCoverageRow16
  · exact ramseyCoverageRow17
  · exact ramseyCoverageRow18
  · exact ramseyCoverageRow19
  · exact ramseyCoverageRow20
  · exact ramseyCoverageRow21
  · exact ramseyCoverageRow22
  · exact ramseyCoverageRow23
  · exact ramseyCoverageRow24
  · exact ramseyCoverageRow25
  · exact ramseyCoverageRow26
  · exact ramseyCoverageRow27
  · exact ramseyCoverageRow28
  · exact ramseyCoverageRow29
  · exact ramseyCoverageRow30
  · exact ramseyCoverageRow31
  · exact ramseyCoverageRow32
