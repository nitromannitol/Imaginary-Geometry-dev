import IGBlueprint.Lib.N28_2ExpTurnDiagonal
import IGBlueprint.Lib.N5_3LiftDivide

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N29_1

/-- The actual physical divided-difference lift is the difference
of the two carried exponential turns plus the log-coordinate
lift. The diagonal calibration fixes the exact equality across
all pairs of a sufficiently small final live interval. -/
theorem projected_chart_turn {J : Set ℝ} (hJ : Convex ℝ J) (hJn : J.Nonempty)
    {U : Set ℂ} {F : ℂ→ℂ} {x y : ℂ} {a b : ℝ→ℂ}
    (ha : ContinuousOn a J) (hb : ContinuousOn b J) (hai : InjOn a J) (hbi : InjOn b J)
    (haE : InjOn (fun t=>Complex.exp (a t)) J)
    (hU : MapsTo (fun t=>Complex.exp (a t)+x) J U)
    (hPos : ∀ t∈J,Complex.exp (b t)+y=F (Complex.exp (a t)+x))
    {L : ℝ→ℝ→ℝ} (hLc : ContinuousOn (Function.uncurry L) (J×ˢJ))
    (hArg : ∀ s∈J,∀ t∈J,s≠t→ArgOf (L s t) ((b t-b s)/(a t-a s)))
    {M : ℂ×ℂ→ℝ} (hMc : ContinuousOn M (U×ˢU))
    (hM : ∀ p∈U×ˢU,ArgOf (M p) (N4_2.dd F p.1 p.2))
    (hDiag : ∀ s∈J,L s s+(b s).im-(a s).im=M (Complex.exp (a s)+x,Complex.exp (a s)+x))
    {ε : ℝ} (hTurn : ContinuousOn (Function.uncurry expTurn) {p : ℂ×ℂ|‖p.2-p.1‖<ε})
    (hTArg : ∀ u v : ℂ,‖v-u‖<ε→u≠v→ArgOf (expTurn u v) ((Complex.exp v-Complex.exp u)/(v-u)))
    (hCloseA : ∀ s∈J,∀ t∈J,‖a t-a s‖<ε)
    (hCloseB : ∀ s∈J,∀ t∈J,‖b t-b s‖<ε) :
    ∀ s∈J,∀ t∈J,L s t+expTurn (b s) (b t)-expTurn (a s) (a t)=
      M (Complex.exp (a s)+x,Complex.exp (a t)+x) := by
  let P := fun t=>Complex.exp (a t)+x
  let D := J×ˢJ
  let A := fun p : ℝ×ℝ=>L p.1 p.2+expTurn (b p.1) (b p.2)
  let B := fun p : ℝ×ℝ=>M (P p.1,P p.2)+expTurn (a p.1) (a p.2)
  have haPair : ContinuousOn (fun p : ℝ×ℝ=>(a p.1,a p.2)) D :=
    (ha.comp continuous_fst.continuousOn (fun p hp=>hp.1)).prodMk
      (ha.comp continuous_snd.continuousOn (fun p hp=>hp.2))
  have hbPair : ContinuousOn (fun p : ℝ×ℝ=>(b p.1,b p.2)) D :=
    (hb.comp continuous_fst.continuousOn (fun p hp=>hp.1)).prodMk
      (hb.comp continuous_snd.continuousOn (fun p hp=>hp.2))
  have hP : ContinuousOn P J := (Complex.continuous_exp.comp_continuousOn ha).add continuousOn_const
  have hPP : ContinuousOn (fun p : ℝ×ℝ=>(P p.1,P p.2)) D :=
    (hP.comp continuous_fst.continuousOn (fun p hp=>hp.1)).prodMk
      (hP.comp continuous_snd.continuousOn (fun p hp=>hp.2))
  have hAc : ContinuousOn A D := hLc.add (hTurn.comp hbPair (fun p hp=>hCloseB _ hp.1 _ hp.2))
  have hBc : ContinuousOn B D := (hMc.comp hPP (fun p hp=>⟨hU hp.1,hU hp.2⟩)).add
    (hTurn.comp haPair (fun p hp=>hCloseA _ hp.1 _ hp.2))
  have hδint (p : ℝ×ℝ) (hp : p∈D) : ∃ n : ℤ,A p-B p=n*fullTurn := by
    by_cases he : p.1=p.2
    · refine ⟨0,?_⟩
      have h := hDiag p.1 hp.1
      rw [he] at h
      simp only [A,B,P,he,expTurn,if_pos rfl,add_zero,Int.cast_zero,zero_mul]
      linarith
    · have h₁ := hArg _ hp.1 _ hp.2 he
      have h₂ := hTArg (b p.1) (b p.2) (hCloseB _ hp.1 _ hp.2) (hbi.ne hp.1 hp.2 he)
      have h₃ := hTArg (a p.1) (a p.2) (hCloseA _ hp.1 _ hp.2) (hai.ne hp.1 hp.2 he)
      have hPne : P p.1≠P p.2 := fun hh=>he (haE hp.1 hp.2 (add_right_cancel hh))
      have h₄ := hM (P p.1,P p.2) ⟨hU hp.1,hU hp.2⟩
      change ArgOf (M (P p.1,P p.2)) (N4_2.dd F (P p.1) (P p.2)) at h₄
      rw [N4_2.dd,if_neg hPne,←neg_div_neg_eq,neg_sub,neg_sub] at h₄
      have h₅ := argOf_product h₁ h₂
      have h₆ := argOf_product h₄ h₃
      have hEq₁ : ((b p.2-b p.1)/(a p.2-a p.1))*
          ((Complex.exp (b p.2)-Complex.exp (b p.1))/(b p.2-b p.1))=
          (F (P p.2)-F (P p.1))/(a p.2-a p.1) := by
        have hbne := sub_ne_zero.2 (hbi.ne hp.2 hp.1 he.symm)
        have hDiff : Complex.exp (b p.2)-Complex.exp (b p.1)=F (P p.2)-F (P p.1) := by
          rw [←hPos _ hp.2,←hPos _ hp.1];ring
        rw [hDiff]
        field_simp [hbne,sub_ne_zero.2 (hai.ne hp.2 hp.1 he.symm)] <;> ring
      have hEq₂ : ((F (P p.2)-F (P p.1))/(P p.2-P p.1))*
          ((Complex.exp (a p.2)-Complex.exp (a p.1))/(a p.2-a p.1))=
          (F (P p.2)-F (P p.1))/(a p.2-a p.1) := by
        have hDiff : Complex.exp (a p.2)-Complex.exp (a p.1)=P p.2-P p.1 := by dsimp [P];ring
        rw [hDiff]
        field_simp [sub_ne_zero.2 hPne.symm,sub_ne_zero.2 (hai.ne hp.2 hp.1 he.symm)]
      rw [hEq₁] at h₅
      rw [hEq₂] at h₆
      exact ArcTurn.argOf_sub h₅ h₆
  obtain ⟨u,hu⟩ := hJn
  intro s hs t ht
  have he := connected_turn_constant (hJ.prod hJ).isPreconnected (hAc.sub hBc) hδint
    (show (s,t)∈D from ⟨hs,ht⟩) (show (u,u)∈D from ⟨hu,hu⟩)
  have hzero := hDiag u hu
  change L s t+expTurn (b s) (b t)-(M (P s,P t)+expTurn (a s) (a t))=
    L u u+expTurn (b u) (b u)-(M (P u,P u)+expTurn (a u) (a u)) at he
  have huA : expTurn (a u) (a u)=(a u).im := by simp [expTurn]
  have huB : expTurn (b u) (b u)=(b u).im := by simp [expTurn]
  rw [huA,huB] at he
  change L s t+expTurn (b s) (b t)-expTurn (a s) (a t)=M (P s,P t)
  -- Simplify the diagonal only; the two off-diagonal corrections remain real.
  linarith

end IGBlueprint.Lib.N28_2
