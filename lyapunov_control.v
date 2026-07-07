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
Hypothesis Missym : forall q, (M q) \is sym n R.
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
(* TODO integral gain formalization? *)

Variable L : 'M[R]_n.
Variable alpha_r : R -> 'rV[R]_n. (* TODO formaliser sa definition*)
Hypothesis alpha_r_derive : forall t, derivable alpha_r t 1.
Definition s := alpha_r - alpha. 

Lemma Misinv : forall t, (M (q t)) \in unitmx.
(* TODO *)
Admitted.

(* TODO reference configuration acceleration*)
Definition alpha_dot3 t := 'D_1 alpha_r t + (invmx ((M (q t))^T) *m L^T *m (s t)^T)^T.

(* juste utiliser symE*)
Lemma Msym : forall t, (M (q t))^T = M (q t).
Proof.
move => t.
move: (Missym (q t)).
rewrite symE //=.
symmetry.
by apply /eqP.
Qed.

Hypothesis sis0 : alpha = alpha_r . (* IMPORTANT : on est dans le cas "parfait".
                                       comment formaliser le cas imparfait? *)
Variable up : 'rV[R]_n.
Hypothesis uup : u = up.
Lemma eqn3 t : up^T= (M (q t)) *m (alpha_dot3 t)^T + (C (q t) (alpha t)) *m (alpha t)^T + g (q t) - tau_ext (q t) + L^T *m (s t)^T. 
Proof.
rewrite -uup.
rewrite (eqn2 t) !sis0 /= /alpha_dot3 /alpha_dot sis0 /=.
have s0 : s = 0 by rewrite /s sis0 //= subrr.
have H : M (q t) *m invmx ((M (q t))) = 1.
  rewrite mulmxV => //=; last first.
    by rewrite Misinv.
rewrite !Msym /=.
by rewrite !trmx_mul /= !trmxK /= !mulmxA /= !trmx_inv //= s0 !mul0mx !trmx0 !mulmx0 !addr0.
Qed.

Variable K : 'M[R]_n.
Hypothesis Kisposdef : posdefmx K.
Hypothesis L_eq : forall t, L = (C (q t) (alpha t)) + K.
Hypothesis r_dot3 : alpha_dot3 = 'D_1 alpha_r.
Lemma eqn5 t : 
up^T = (M (q t)) *m ('D_1 alpha_r t)^T + (C (q t) (alpha t)) *m (alpha_r t)^T + g (q t) - tau_ext (q t) + K^T *m (s t)^T. 
Proof.
rewrite -uup.
have eqn3' := eqn3 t.
rewrite (L_eq t) in eqn3'.
rewrite /s. rewrite /s in eqn3'.
rewrite -uup in eqn3'.
rewrite eqn3'.
have s0 : s = 0 by rewrite /s sis0 //= subrr.
by rewrite !sis0 /= subrr !trmx0 !mulmx0 !addr0 r_dot3.
Qed.

Lemma eqn6 t : M(q t) *m ('D_1 s t)^T = - C (q t) (alpha t) *m (s t)^T -  K^T *m (s t)^T. 
Proof.
have eqn1' := eqn1 t.
have H5 := eqn5 t.
rewrite uup H5 /= /alpha_dot in eqn1'.
rewrite /s /=.
have H : M (q t) *m invmx ((M (q t))) = 1.
  rewrite mulmxV => //=; last first.
  by rewrite Misinv.
rewrite !deriveD => //=.
rewrite (_ : 'D_1 (- alpha) t = - ('D_1 alpha t)); last first.
  by rewrite deriveN. 
have eqn1'' :
    M (q t) *m ('D_1 alpha t)^T + C (q t) (alpha t) *m (alpha t)^T =
    M (q t) *m ('D_1 alpha_r t)^T + C (q t) (alpha t) *m (alpha_r t)^T +
    K^T *m ((alpha_r - alpha) t)^T.
  move: eqn1'.
  rewrite [in X in _ = X -> _]addrAC.
  rewrite -[in X in _ = X -> _]addrA.
  rewrite -[in X in _ = X -> _]addrA.
  rewrite [- tau_ext (q t) + (tau_ext (q t) + K^T *m ((alpha_r - alpha) t)^T)]addrA.
  rewrite [- tau_ext (q t) + tau_ext (q t)]addNr.
  rewrite add0r.
  rewrite [X in _ = X]addrAC.
  by move=> /addIr.
rewrite linearB /= mulmxBr linearB /= mulmxBr mulmxBr.
apply/eqP. 
rewrite -subr_eq -addrA addrC eq_sym -subr_eq -addrA.
apply/eqP.
move: eqn1''.
rewrite addrC [X in _ = X -> _]addrC => /(canRL (addrK _)) ->.
rewrite addrA addrAC addrC !opprD addrA !opprK.
have hK : K^T *m ((alpha_r - alpha) t)^T =
          K^T *m (alpha_r t)^T - K^T *m (alpha t)^T.
  by rewrite -mulmxBr -linearB.
rewrite hK.
have cK :
    - (K^T *m (alpha_r t)^T - K^T *m (alpha t)^T) - M (q t) *m ('D_1 alpha_r t)^T -
    C (q t) (alpha t) *m (alpha_r t)^T + C (q t) (alpha t) *m (alpha t)^T +
    (K^T *m (alpha_r t)^T - K^T *m (alpha t)^T)
  = - M (q t) *m ('D_1 alpha_r t)^T - C (q t) (alpha t) *m (alpha_r t)^T +
    C (q t) (alpha t) *m (alpha t)^T.
  set X := K^T *m (alpha_r t)^T - K^T *m (alpha t)^T.
  rewrite addrAC [_ + X]addrC !addrA subrr add0r //=.
  by rewrite mulNmx.
rewrite cK /= mulNmx opprK /=.
by rewrite !mulNmx addrAC.
by apply derivableN.
Qed. 

End physicalmodel.
End PhysicalModel.
