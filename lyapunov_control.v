From HB Require Import structures.
From mathcomp Require Import all_boot all_algebra ring.
From mathcomp Require Import interval_inference.
From mathcomp Require Import boolp classical_sets functions reals order.
From mathcomp Require Import topology normedtype landau sequences derive realfun.
From mathcomp Require Import matrix_normedtype.
From mathcomp Require Import esum matrix ssralg.
From robot Require Import ssr_ext euclidean rigid frame skew derive_matrix.
From robot Require Import tilt_mathcomp tilt_analysis tilt_robot tilt_lyapunov.
From robot Require Import ode tilt_stability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Def Num.Theory GRing.BaseAddMagma.Exports.
Import numFieldNormedType.Exports.

Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Definition S2 {R : realType} := [set x : 'rV[R]_3 | `|x|_e = 1].

Module PhysicalModel.
Section physicalmodel.
Variable R : realType.
Variable n : nat.
Definition Q := [set : 'rV[R]_n]. (* configuration space *)
Variable q : R -> 'rV[R]_n.
Hypothesis qinQ : forall t, q t \in Q.
Variable alpha : R -> 'rV[R]_n.  (* configuration velocity *)
Variable g : 'rV[R]_n -> 'cV[R]_n. 
Variable M : 'rV[R]_n -> 'M[R]_n. (* mass matrix *)
Hypothesis Misposdef : forall q, posdefmx (M q).
Variable p : nat. (* nombre d'efforts externes *)
Variable f_ext : 'I_p -> 'rV[R]_n -> 'rV[R]_6.  (* cinématique directe du point i *)
Variable F_ext : 'I_p -> 'cV[R]_6. 
Definition J (i : 'I_p) (qv : 'rV[R]_n) : 'M[R]_(6, n) := (jacobian (f_ext i) qv)^T.
Variable C : 'rV[R]_n -> 'rV[R]_n -> 'M[R]_n. (* coriolis and centripetal effects *)
Definition tau_ext (qv : 'rV[R]_n) : 'cV[R]_n  := \sum_(i < p) (J i qv)^T *m (F_ext i).
Variable u : 'rV[R]_n.
Definition alpha_dot t := 'D_1 alpha t.
Hypothesis alpha_derivable : forall t, derivable alpha t 1.
Hypothesis eqn1 : forall t, 
  (M (q t)) *m (alpha_dot t)^T + (C (q t) (alpha t)) *m (alpha t)^T + g (q t)
  = u^T + tau_ext (q t).
(* TODO voir dependance au temps ? typiquement ca peut etre n'importe quoi t? 
   a autre chose ? *)

Lemma eqn2 t : u^T = (M (q t)) *m (alpha_dot t)^T + (C (q t) (alpha t)) *m (alpha t)^T + g (q t) - tau_ext (q t). Proof. by rewrite (eqn1 t) -addrA subrr addr0. Qed.
(* TODO integral gain formalization *)

Variable L : 'M[R]_n.
Variable alpha_r : R -> 'rV[R]_n. (* TODO formaliser sa definition*)
Definition s := alpha_r - alpha.

Lemma Misinv : forall t, (M (q t)) \in unitmx.
(* TODO *)
(* THEOREME SPECTRAL *)
Admitted.

(* TODO reference configuration acceleration*)
Definition alpha_dot3 t := 'D_1 alpha_r t + (invmx ((M (q t))^T) *m L^T *m (s t)^T)^T.

Lemma Msym : forall t, (M (q t))^T = M (q t).
Proof.
Admitted.

Lemma eqn3 t : u^T = (M (q t)) *m (alpha_dot3 t)^T + (C (q t) (alpha t)) *m (alpha t)^T + g (q t) - tau_ext (q t) + L^T *m (s t)^T. 
Proof.
rewrite (eqn2 t) /s /=.
have H : M (q t) *m invmx ((M (q t))) = 1.
  rewrite mulmxV => //=; last first.
    by rewrite Misinv.
rewrite /alpha_dot3 /alpha_dot /=.
rewrite !Msym /=.
Search ((_ *m _)^T).
rewrite !trmx_mul /= !trmxK /= !mulmxA /= !trmx_inv //=.
rewrite !mulmxDl /= !addrA /=.
Search invmx.
Admitted.

Variable K : 'M[R]_n.
Hypothesis Kisposdef : posdefmx K.
Hypothesis L_eq : forall t, L = (C (q t) (alpha t)) + K.
Lemma eqn4 t : 
u^T = (M (q t)) *m (alpha_dot3 t)^T + (C (q t) (alpha t)) *m (alpha t)^T + g (q t) - tau_ext (q t) + K^T *m (s t)^T. 
Proof.
have eqn3' := eqn3 t.
rewrite (L_eq t) in eqn3'.
rewrite /s. rewrite /s in eqn3'.
rewrite eqn3'.
rewrite /alpha_dot3 /=.
f_equal.
Abort.


End physicalmodel.
End PhysicalModel.
