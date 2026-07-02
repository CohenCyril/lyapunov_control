{ lib, mkRocqDerivation, rocq-core, stdlib
, hierarchy-builder, mathcomp-fingroup, mathcomp-algebra
, mathcomp-solvable, mathcomp-field, mathcomp-analysis
, mathcomp-real-closed
, robot-rocq
}:

mkRocqDerivation {
  pname = "lyapunov_control";
  version = "dev";
  src = ./.;	

  propagatedBuildInputs = [
    stdlib
    hierarchy-builder
    mathcomp-fingroup
    mathcomp-algebra
    mathcomp-solvable
    mathcomp-field
    mathcomp-analysis
    mathcomp-real-closed
    robot-rocq
  ];

  meta = {
    description = "Lyapunov stability control formalization";
  };
}