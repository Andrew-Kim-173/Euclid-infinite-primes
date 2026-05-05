import Lake
open Lake DSL

package euclidproof where
  moreServerArgs := #[
    "-Dlinter.unusedVariables=false",
    "-DquotPrecheck=false",
    "-DwarningAsError=false",
    "-Dpp.unicode.fun=true"
  ]

@[default_target]
lean_lib Infinite_primes where
  -- 이미지의 Infinite_primes 폴더 내의 Lean 파일들을 빌드 대상으로 설정

-- Heather Macbeth의 math2001 라이브러리를 의존성으로 추가
require math2001 from git "https://github.com/hrmacbeth/math2001.git" @ "main"
