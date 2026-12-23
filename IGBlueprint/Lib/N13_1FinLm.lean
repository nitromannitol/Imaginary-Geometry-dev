import IGBlueprint.Lib.N13_1FinVal
import IGBlueprint.Lib.N13_1FinSlim

/-!
# Node 13.1: the two cut charts converge

`Ins F e`: the pair `e` of end segments lies in the image of the frame `F`. `two_lim`: if the frames and the end
segments converge, then the two charts can be scaled so that they converge.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N13_1Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_4Fin
open IGBlueprint.Lib.N17_2Chart (mem_half aff aff_pt pole_mem pt_zero_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- A pair of end segments in the image of a frame. -/
structure Ins (F : SphereMap) (e : StubPair) : Prop where
  s1 : e.1.Simple
  s2 : e.2.Simple
  dj : Disjoint e.1.trace e.2.trace
  z1 : e.1.start = pt 0
  z2 : e.2.start = pole
  u1 : e.1.run '' Ioc 0 1 ⊆ F '' half
  u2 : e.2.run '' Ioc 0 1 ⊆ F '' half

theorem ins_of {F : SphereMap} {e : StubPair} {U : Region} {n : ℝ} (hU : F '' half = U) (he : e.inside U n) :
    Ins F e := by
  subst hU
  obtain ⟨-, i1, i2, i3, i4, i5, -, -, -, i6, i7⟩ := he
  exact ⟨i1, i2, i3, i4, i5, i6, i7⟩

variable {F : SphereMap} {e : StubPair}

theorem Ins.first (h : Ins F e) (hE : Emb F) (h0 : F (pt 0) = pt 0) : ∃ a, Stub a ∧ a.map F = e.1 :=
  (Fine.of_emb hE h0).lift_stub h.s1 (h.z1.trans h0.symm) h.u1

theorem Ins.second (h : Ins F e) (hE : Emb F) (h0 : F (pt 0) = pt 0) {a : Curve} (sa : Stub a)
    (ea : a.map F = e.1) {h₁ : SphereMap} {r₁ : Side → ℝ → ℝ} (s₁ : Slit a h₁ r₁) :
    ∃ b, Stub b ∧ b.map (F ∘ h₁ ∘ exchange) = e.2 := by
  have hF := Fine.of_emb hE h0
  refine (hF.comp ((s₁.fine sa).comp Fine.exch)).lift_stub h.s2 (h.z2.trans ?_) ?_
  · show pole = F (h₁ (exchange (pt 0)))
    rw [N7_1C.exchange_zero, s₁.chart.2.2, hE.inf]
  · rw [show F ∘ h₁ ∘ exchange = (F ∘ h₁) ∘ exchange from rfl, image_comp, exch_half, Two.imA₀ hF sa ea s₁]
    exact subset_sdiff.2 ⟨h.u2, h.dj.symm.mono_left (image_mono Ioc_subset_Icc_self)⟩

/-- **The two charts converge after dilations.** -/
theorem two_lim {A B h₁ h₂ : SphereMap} {a b : Curve} {r₁ r₂ : Side → ℝ → ℝ}
    (T : Two F e A B a b h₁ h₂ r₁ r₂) {Fn : ℕ → SphereMap} {E : ℕ → StubPair} (hE : ∀ n, Emb (Fn n))
    (h0 : ∀ n, Fn n (pt 0) = pt 0) (hC : N8_1Fin.CC Fn F) (hI : ∀ n, Ins (Fn n) (E n))
    (l1 : Tendsto (fun n => (E n).1) atTop (𝓝 e.1)) (l2 : Tendsto (fun n => (E n).2) atTop (𝓝 e.2)) :
    ∃ (An Bn : ℕ → SphereMap), (∀ n, ∃ a b h₁ h₂ r₁ r₂, Two (Fn n) (E n) (An n) (Bn n) a b h₁ h₂ r₁ r₂) ∧
      N8_1Fin.CC An A ∧ N8_1Fin.CC Bn B := by
  have hF := fun n => Fine.of_emb (hE n) (h0 n)
  choose an sa ea using fun n => (hI n).first (hE n) (h0 n)
  have la : Tendsto an atTop (𝓝 a) := by
    refine lift_lim hC (fun n => (hE n).cont) T.emb.cont (fun n => (sa n).trace_shut) T.sa.trace_shut
      (fun p hp q hq e' => T.fF.sg q hq p (T.sa.kor hp) e') ?_
    simp only [ea, T.ea]; exact l1
  choose f1 ρ1 s1' using fun n => exists_slit (sa n)
  obtain ⟨c, hc, cc1⟩ := slit_lim sa T.sa la s1' T.s₁
  have s1 := fun n => (s1' n).scale (hc n)
  set g1 := fun n => f1 n ∘ aff (c n) 0 with hg1
  have ex := N8_1Fin.CC.const (g := exchange) Fine.exch.cont
  have cA : N8_1Fin.CC (fun n => Fn n ∘ g1 n) (F ∘ h₁) :=
    hC.comp cc1 (fun n => ((s1 n).fine (sa n)).maps) (T.s₁.fine T.sa).maps
  have cM : N8_1Fin.CC (fun n => Fn n ∘ g1 n ∘ exchange) (F ∘ h₁ ∘ exchange) :=
    cA.comp ex (fun _ => Fine.exch.maps) Fine.exch.maps
  have fM := fun n => (hF n).comp (((s1 n).fine (sa n)).comp Fine.exch)
  choose bn sb eb using fun n => (hI n).second (hE n) (h0 n) (sa n) (ea n) (s1 n)
  have lb : Tendsto bn atTop (𝓝 b) := by
    refine lift_lim cM (fun n => (fM n).cont) T.fM.cont (fun n => (sb n).trace_shut) T.sb.trace_shut
      (fun p hp q hq e' => T.fM.sg q hq p (T.sb.kor hp) e') ?_
    have e1 : (fun n => (bn n).map (Fn n ∘ g1 n ∘ exchange)) = fun n => (E n).2 := funext eb
    rw [e1, T.eb]; exact l2
  choose f2 ρ2 s2' using fun n => exists_slit (sb n)
  obtain ⟨d, hd, cc2⟩ := slit_lim sb T.sb lb s2' T.s₂
  have s2 := fun n => (s2' n).scale (hd n)
  refine ⟨fun n => Fn n ∘ g1 n, fun n => Fn n ∘ g1 n ∘ exchange ∘ (f2 n ∘ aff (d n) 0), fun n => ?_,
    cA.congr (.of_forall fun _ _ _ => rfl) T.hA, ?_⟩
  · exact ⟨an n, bn n, g1 n, _, _, _, hE n, h0 n, sa n, sb n, ea n, eb n, s1 n, s2 n, fun _ _ => rfl, fun _ _ => rfl⟩
  · exact (cM.comp cc2 (fun n => ((s2 n).fine (sb n)).maps) (T.s₂.fine T.sb).maps).congr
      (.of_forall fun _ _ _ => rfl) T.hB

end IGBlueprint.Lib.N13_1Fin
