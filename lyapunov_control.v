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

Instance is_derive_mulmx {R : realFieldType} {V : normedModType R} n m p
    (M : V -> 'M[R]_(n, m)) M'
    (N : V -> 'M[R]_(m, p)) N' (t : V) w :
  is_derive t w M M'  -> is_derive t w N N' ->
  is_derive t w (fun t => M t *m N t) ((M' *m N t) + (M t *m N')).
Admitted.

Module PhysicalModel.
Section physicalmodel.
Variable R : realType.
Variable n : nat.
Hypothesis n_gt0 : (0 < n)%N.
Let Q := [set : 'rV[R]_n]. (* configuration space *)
Variable q : R -> 'rV[R]_n.
Hypothesis qinQ : forall t, q t \in Q.
Variable alpha : R -> 'rV[R]_n.  (* configuration velocity *)
Variable g : 'rV[R]_n -> 'cV[R]_n. 
Variable M : 'rV[R]_n -> 'M[R]_n. (* mass matrix *)
Hypothesis Misposdef : forall q, posdefmx (M q).
Hypothesis Missym : forall q, (M q) \is sym n R.
Hypothesis q_derivable : forall t : R, derivable q t 1.
Hypothesis Mq_derivable : forall t : R, derivable (fun t0 => M (q t0)) t 1.
Variable p : nat. (* nombre d'efforts externes *)
Variable f_ext : 'I_p -> 'rV[R]_n -> 'rV[R]_6.  (* cinématique directe du point i *)
Variable F_ext : 'I_p -> 'cV[R]_6. 
Let J (i : 'I_p) (qv : 'rV[R]_n) : 'M[R]_(6, n) := (jacobian (f_ext i) qv)^T.
Variable C : 'rV[R]_n -> 'rV[R]_n -> 'M[R]_n. (* coriolis and centripetal effects *)
Let tau_ext (qv : 'rV[R]_n) : 'cV[R]_n  := \sum_(i < p) (J i qv)^T *m (F_ext i).
Variable u : 'rV[R]_n.
Let alpha_dot t := 'D_1 alpha t.
Hypothesis alpha_derivable : forall t, derivable alpha t 1.
Hypothesis eqn1 : forall t, 
  (M (q t)) *m (alpha_dot t)^T + (C (q t) (alpha t)) *m (alpha t)^T + g (q t)
  = u^T + tau_ext (q t).
(* TODO voir dependance au temps ? typiquement ca peut etre n'importe quoi t? 
   a autre chose ? *)

Lemma eqn2 t : u^T = (M (q t)) *m (alpha_dot t)^T + (C (q t) (alpha t)) *m (alpha t)^T + g (q t) - tau_ext (q t). Proof.
 by rewrite (eqn1 t) -addrA subrr addr0. Qed.
(* TODO integral gain formalization? *)

Variable L : 'M[R]_n.
Variable alpha_r : R -> 'rV[R]_n. (* TODO formaliser sa definition*)
Hypothesis alpha_r_derive : forall t, derivable alpha_r t 1.
Let s := alpha_r - alpha. 

Lemma Misinv : forall t, (M (q t)) \in unitmx.
(* TODO *)
Admitted.

(* TODO reference configuration acceleration*)
Let alpha_dot3 t : 'rV_n := 'D_1 alpha_r t + (invmx ((M (q t))^T) *m L^T *m (s t)^T)^T.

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

Let V1 t := 2^-1 *m (s t) *m (M \o q) t *m (s t)^T.

Lemma V1_diff t : derivable V1 t 1.
Proof.
rewrite /V1 /s.
apply/derivable_mulmx => //=.
apply/derivable_mulmx => //=.
apply/derivable_mulmx => //=.
apply/derivableD => //=.
apply/derivableN => //=.
rewrite derivable_trmx.
apply/derivableD => //=.
apply/derivableN => //=.
Qed.

Lemma is_derive_V1 t M' sT' :   
  is_derive t (1 : R^o) (M \o q) M' ->
  is_derive t (1 : R^o) (fun t => (s t)^T) sT' ->
  is_derive t (1 : R^o) V1 (2^-1 *m s t *m (M' *m (s t)^T + 2 *m M (q t) *m sT')).
Proof.
move=> der_Mq der_sT.
Set Typeclasses Debug.
rewrite /V1.
eapply is_derive_mulmx.
Fail typeclasses eauto.
STOP.

Admitted.


Lemma derive_V1 t : 'D_1 V1 t =_wd 2^-1 *m s t *m
             ('D_1 (M \o q) t *m (s t)^T 
              + 2 *m M (q t) *m 'D_1 (fun t => (s t)^T) t).
Proof.
rewrite /= /V1 /=.
under eq_fun do rewrite -!mulmxA.
rewrite !derive_mulmx => //=.
rewrite !fctE /=.
rewrite derive_cst mul0mx add0r /=.
rewrite -!mulmxA.
congr(_*m_).
rewrite !derive_trmx => //=.
rewrite !mulmxA /=.
rewrite (_ : (fun t0 => s t0 *m (M (q t0) *m (s t0)^T)) 
           = fun t0 => (fun t0 => s t0) t0 *m (fun t0 => M (q t0) *m (s t0)^T) t0);
  last by [].
have [n' Hn] : {n' | n = n'.+1}.
  exists n.-1. 
  rewrite prednK //=.
  subst n.
rewrite !derive_mulmx => //=.
rewrite !derive_trmx => //=.
rewrite mulmxDr [in RHS]mulmxDr !mulmxA.
have MsymT : M (q t) = (M (q t))^T.
  by apply/eqP; rewrite -symE Missym.
have Hswap : 'D_1 s t *m (M (q t) *m (s t)^T)
           = s t *m M (q t) *m ('D_1 s t)^T.
  have hs : ('D_1 s t *m (M (q t) *m (s t)^T))^T
          = s t *m M (q t) *m ('D_1 s t)^T.
    by rewrite !trmx_mul /= !trmxK -MsymT.
  have hB : (s t *m M (q t) *m ('D_1 s t)^T)^T
          = s t *m M (q t) *m ('D_1 s t)^T.
    by rewrite {1}[s t *m M (q t) *m ('D_1 s t)^T]mx11_scalar
               tr_scalar_mx -mx11_scalar.
  by rewrite -[LHS]trmxK hs hB.
rewrite -mulmxA Hswap.
rewrite addrA -[s t *m M (q t) *m ('D_1 s t)^T + _]addrC.
rewrite -addrA -mulmxDl.
congr (_ + _ *m _).
rewrite -!mulmxA.
rewrite -mulmxDr.
congr(_ *m _).
change (2 *m M (q t)) with ((1 + 1) *m M (q t)).
by rewrite mulmxDl mul1mx => //=.
rewrite /s => //=.
apply: ex_derive.
apply derivableD => //=.
apply derivableN => //=.
rewrite derivable_trmx.
rewrite /s.
apply derivableD => //=.
apply derivableN => //=.
rewrite /s.
apply derivableD => //=.
apply derivableN => //=.
apply/derivable_mulmx => //=.
rewrite /s.
rewrite derivable_trmx.
apply derivableD => //=.
apply derivableN => //=.
rewrite /s.
apply derivableD => //=.
apply derivableN => //=.
apply/derivable_mulmx => //=.
apply derivableD => //=.
apply derivableN => //=.
apply/derivable_mulmx => //=.
rewrite derivable_trmx.
rewrite /s.
apply derivableD => //=.
apply derivableN => //=.
Qed.

End physicalmodel.
End PhysicalModel.
