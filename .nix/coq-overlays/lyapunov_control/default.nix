{ lib, mkCoqDerivation, coq, stdlib
, hierarchy-builder, mathcomp-fingroup, mathcomp-algebra
, mathcomp-solvable, mathcomp-field, mathcomp-analysis
, mathcomp-real-closed, mathcomp-algebra-tactics
, robot-rocq
}:

mkCoqDerivation {
  pname = "lyapunov_control";
  version = "dev";
  src = ../../..; #

  propagatedBuildInputs = [
    stdlib
    hierarchy-builder
    mathcomp-fingroup
    mathcomp-algebra
    mathcomp-solvable
    mathcomp-field
    mathcomp-analysis
    mathcomp-real-closed
    mathcomp-algebra-tactics
    robot-rocq
  ];

  meta = {
    description = "Lyapunov stability control formalization";
  };
}