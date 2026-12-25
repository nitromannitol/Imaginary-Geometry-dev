import IGBlueprint.Lib.PrintedP4DiskGerm
import IGBlueprint.Lib.PrintedP4DiskStay
import IGBlueprint.Lib.PrintedIV1_8Tip
import IGBlueprint.Lib.N27_1StoppedRead
import IGBlueprint.Lib.N27_3_Extend
import IGBlueprint.Lib.N47_2FinPasClk
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N30_4FinAsm

/-!
# Two flow lines from one tip agree up to the first contact

At the current tip of a line, off the other lines, two rays which continue the line as flow lines
of the field are the same curve up to the time at which the first of them ends. They share a first
piece; the set of pairs of times up to which they agree is compact; and at a largest pair each of
them is a piece of a flow line from a rational point, and the two flow lines do not part.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical unitInterval

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N22_1Fin
  IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N28_4 IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N30_4Fin IGBlueprint.Lib.N30_4FinSMe

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

/-- One of the two curves, stopped, is the other one stopped earlier or at the same time. -/
def SameUpTo (c e : ℝ → Curve) (s T T' : ℝ) : Prop :=
  (∃ u ∈ Ioc s T, c u = e T') ∨ (∃ u ∈ Ioc s T', e u = c T)

/-- The run with the ray of line `i` replaced by `Y`. -/
def withRay (r : SurveyRun d m Ω) (i : Fin n) (Y : Ray) : SurveyRun d m Ω :=
  { r with γ := fun x => Function.update (r.γ x) i Y }

/-- `Y` continues line `i` after the time `s` as a flow line, up to the time `t`. -/
structure FlowFromTip (r : SurveyRun d m Ω) (x : Ω) (i : Fin n) (s t : ℝ) (Y : Ray) : Prop where
  lt : s < t
  regular : Rg d.p (around d.b.U (d.z i)) Y
  past : ∀ v ≤ s, Ray.atClock (around d.b.U (d.z i)) Y v
    = Ray.atClock (around d.b.U (d.z i)) (r.γ x i) v
  domain : (withRay r i Y).complement x = r.complement x
  field : (withRay r i Y).field x = r.field x
  free : ∀ v ∈ Icc s t, tipFree (withRay r i Y) x i v
  start : outgoingFree (withRay r i Y) x i s
  goes : ∀ v, s < v → v < t → followsNear (withRay r i Y) x i s v

theorem withRay_line (r : SurveyRun d m Ω) (x : Ω) (i : Fin n) (Y : Ray) :
    (withRay r i Y).γ x i = Y := by
  show Function.update (r.γ x) i Y i = Y
  simp

/-! ## Curves of continuous paths -/

/-- The path `f` on `[s,u]`, read on the unit interval. -/
def rawSeg (f : ℝ → ℂ) (hf : Continuous f) (s u : ℝ) : RawCurve :=
  ⟨fun y => pt (f (s+(u-s)*(y:ℝ))), OnePoint.continuous_coe.comp (hf.comp (by fun_prop))⟩

/-- A path as a passage. -/
def bare (f : ℝ → ℂ) : Passage := ⟨univ, f, fun _ _ => 0, 0⟩

theorem piece_rawSeg (f : ℝ → ℂ) (hf : Continuous f) (s u : ℝ) :
    (bare f).piece s u = Curve.ofRaw (rawSeg f hf s u) :=
  N17_2Chart.ofFun_eq (fun _ => rfl)

theorem cost_of_eq {p q : RawCurve} (h : Curve.ofRaw p = Curve.ofRaw q) : matchCost p q = 0 := by
  rw [← CurveBorel.fd_ofRaw, h, CurveBorel.fd_ofRaw, CurveBorel.matchCost_self]

/-- A change of clock from `[s,u]` to `[t,v]` along which the two paths agree. -/
structure Clk2 (f g : ℝ → ℂ) (s u t v : ℝ) (ψ : ℝ → ℝ) : Prop where
  mono : StrictMonoOn ψ (Icc s u)
  cont : ContinuousOn ψ (Icc s u)
  left : ψ s = t
  right : ψ u = v
  pos : EqOn (g ∘ ψ) f (Icc s u)

theorem Clk2.maps {f g : ℝ → ℂ} {s u t v : ℝ} {ψ : ℝ → ℝ} (h : Clk2 f g s u t v ψ)
    (hsu : s ≤ u) : MapsTo ψ (Icc s u) (Icc t v) := fun x hx =>
  ⟨h.left ▸ h.mono.monotoneOn (left_mem_Icc.2 hsu) hx hx.1,
    h.right ▸ h.mono.monotoneOn hx (right_mem_Icc.2 hsu) hx.2⟩

theorem Clk2.restrict {f g : ℝ → ℂ} {s u t v : ℝ} {ψ : ℝ → ℝ} (h : Clk2 f g s u t v ψ)
    {a b : ℝ} (ha : s ≤ a) (hb : b ≤ u) : Clk2 f g a b (ψ a) (ψ b) ψ :=
  ⟨h.mono.mono (Icc_subset_Icc ha hb), h.cont.mono (Icc_subset_Icc ha hb), rfl, rfl,
    h.pos.mono (Icc_subset_Icc ha hb)⟩

theorem Clk2.piece {f g : ℝ → ℂ} {s u t v : ℝ} {ψ : ℝ → ℝ} (h : Clk2 f g s u t v ψ)
    (hf : Continuous f) (hg : Continuous g) (hsu : s < u) :
    (bare f).piece s u = (bare g).piece t v := by
  have htv : t < v := by
    rw [← h.left, ← h.right]
    exact h.mono (left_mem_Icc.2 hsu.le) (right_mem_Icc.2 hsu.le) hsu
  refine IGBlueprint.Lib.N27_3.piece_eq_of_corr (φ := ψ) hsu htv
    ⟨h.mono, h.cont, h.left, h.right, ?_, fun x hx => (h.pos hx).symm⟩
    hf.continuousOn hg.continuousOn
  have := intermediate_value_Icc hsu.le h.cont
  rwa [h.left, h.right] at this

/-- The path is constant on no subinterval of `[s,u]`. -/
def Moves (f : ℝ → ℂ) (s u : ℝ) : Prop :=
  ∀ a b, s ≤ a → a < b → b ≤ u → ¬ ∀ x ∈ Icc a b, f x = f a

theorem Moves.raw {f : ℝ → ℂ} {s u : ℝ} (h : Moves f s u) (hf : Continuous f) (hsu : s < u) :
    ∀ a b : unitInterval, a < b → ¬ ∀ y ∈ Icc a b, rawSeg f hf s u y = rawSeg f hf s u a := by
  intro a b hab hc
  have hus : 0 < u - s := by linarith
  have hab' : (a:ℝ) < b := hab
  refine h (s+(u-s)*(a:ℝ)) (s+(u-s)*(b:ℝ)) (by nlinarith [a.2.1])
    (by nlinarith) (by nlinarith [b.2.2]) fun x hx => ?_
  have h1 : (a:ℝ) ≤ (x-s)/(u-s) := by
    rw [le_div_iff₀ hus]; nlinarith [hx.1]
  have h2 : (x-s)/(u-s) ≤ (b:ℝ) := by
    rw [div_le_iff₀ hus]; nlinarith [hx.2]
  have h3 := hc ⟨(x-s)/(u-s), a.2.1.trans h1, h2.trans b.2.2⟩ ⟨h1, h2⟩
  have h4 := OnePoint.coe_injective h3
  have h5 : s+(u-s)*((x-s)/(u-s)) = x := by field_simp; ring
  rwa [h5] at h4

/-- Equal curves of two paths which never rest give a change of clock. -/
theorem clk_of_cost {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) {s u t v : ℝ}
    (hsu : s < u) (htv : t < v) (mf : Moves f s u) (mg : Moves g t v)
    (h : matchCost (rawSeg f hf s u) (rawSeg g hg t v) = 0) : ∃ ψ, Clk2 f g s u t v ψ := by
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N27_1.Q025.Items.Transfer.exists_orderIso_of_matchCost h
    (mf.raw hf hsu) (mg.raw hg htv)
  have hus : 0 < u - s := by linarith
  have hvt : 0 < v - t := by linarith
  set pr : ℝ → unitInterval := fun x => projIcc (0 : ℝ) 1 zero_le_one ((x - s) / (u - s)) with hpr
  have hmem : ∀ x ∈ Icc s u, (x - s) / (u - s) ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨div_nonneg (by linarith [hx.1]) hus.le, (div_le_one hus).2 (by linarith [hx.2])⟩
  have hprv : ∀ x ∈ Icc s u, (pr x : ℝ) = (x - s) / (u - s) := fun x hx => by
    simp only [hpr, projIcc_of_mem zero_le_one (hmem x hx)]
  have hprs : pr s = ⊥ := by
    apply Subtype.ext
    rw [hprv s (left_mem_Icc.2 hsu.le)]
    simp
  have hpru : pr u = ⊤ := by
    apply Subtype.ext
    rw [hprv u (right_mem_Icc.2 hsu.le), div_self hus.ne']
    rfl
  refine ⟨fun x => t + (v - t) * (φ (pr x) : ℝ), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have h1 : pr x < pr y := by
      change (pr x : ℝ) < (pr y : ℝ)
      rw [hprv x hx, hprv y hy]
      exact div_lt_div_of_pos_right (by linarith) hus
    have h2 : (φ (pr x) : ℝ) < (φ (pr y) : ℝ) := φ.strictMono h1
    have := mul_lt_mul_of_pos_left h2 hvt
    show t + (v - t) * (φ (pr x) : ℝ) < t + (v - t) * (φ (pr y) : ℝ)
    linarith
  · have : Continuous pr := continuous_projIcc.comp (by fun_prop)
    exact (continuous_const.add (continuous_const.mul
      (continuous_subtype_val.comp (φ.continuous.comp this)))).continuousOn
  · show t + (v - t) * (φ (pr s) : ℝ) = t
    rw [hprs, φ.map_bot]
    change t + (v - t) * (0 : ℝ) = t
    ring
  · show t + (v - t) * (φ (pr u) : ℝ) = v
    rw [hpru, φ.map_top]
    change t + (v - t) * (1 : ℝ) = v
    ring
  · intro x hx
    have := hφ (pr x)
    have h' : g (t + (v - t) * (φ (pr x) : ℝ)) = f (s + (u - s) * (pr x : ℝ)) :=
      OnePoint.coe_injective this
    show g (t + (v - t) * (φ (pr x) : ℝ)) = f x
    rw [h', hprv x hx]
    congr 1
    field_simp
    ring

/-- Two changes of clock into a locally injective path with one start agree. -/
theorem clk_unique {B : Passage} (hB : Tame B) {A : ℝ → ℂ} {s t m : ℝ} {ρ sg : ℝ → ℝ}
    (hρ : ContinuousOn ρ (Icc s m)) (hsg : ContinuousOn sg (Icc s m)) (h0 : ρ s = sg s)
    (eρ : EqOn (B.pos ∘ ρ) A (Icc s m)) (esg : EqOn (B.pos ∘ sg) A (Icc s m)) :
    EqOn ρ sg (Icc s m) := by
  have _ := t
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (s := {x | ρ x = sg x}) ?_ h0 ?_
  · have := (hρ.sub hsg).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0:ℝ)))
    convert this using 1
    ext x
    simp [sub_eq_zero, and_comm]
  · rintro x ⟨hx, hxm⟩
    obtain ⟨δ, hδ, -, -, hinj, -⟩ := hB.arcs (ρ x)
    have hxI : x ∈ Icc s m := Ico_subset_Icc_self hxm
    have hsub : Icc s m ∈ 𝓝[>] x :=
      mem_of_superset (Ioo_mem_nhdsGT hxm.2) fun y hy => ⟨hxm.1.trans hy.1.le, hy.2.le⟩
    have nhds : Icc (ρ x - δ) (ρ x + δ) ∈ 𝓝 (ρ x) := Icc_mem_nhds (by linarith) (by linarith)
    have h1 : ∀ᶠ y in 𝓝[>] x, ρ y ∈ Icc (ρ x - δ) (ρ x + δ) :=
      ((hρ x hxI).mono_of_mem_nhdsWithin hsub) nhds
    have h2 : ∀ᶠ y in 𝓝[>] x, sg y ∈ Icc (ρ x - δ) (ρ x + δ) := by
      have nhds' : Icc (ρ x - δ) (ρ x + δ) ∈ 𝓝 (sg x) := by
        have e : ρ x = sg x := hx
        rwa [← e]
      exact ((hsg x hxI).mono_of_mem_nhdsWithin hsub) nhds'
    filter_upwards [h1, h2, hsub] with y y1 y2 y3
    exact hinj y1 y2 ((eρ y3).trans (esg y3).symm)

/-- **One step past a pair up to which two paths agree.** Both paths are, near that pair, pieces of
two passages which share their stretches until one of them ends. -/
theorem step_on {β γ : ℝ → ℂ} (hβ : Continuous β) (hγ : Continuous γ) {s t t₁ u v : ℝ}
    (mβ : Moves β s t₁) (mγ : Moves γ s t) {ψ : ℝ → ℝ} (hψ : Clk2 β γ s u s v ψ)
    (su : s < u) (ut : u < t₁) (vt : v < t)
    {A B : Passage} (hA : Tame A) (hB : Tame B) {z : ℂ} {a b a' b' T T' : ℝ}
    (au : a < u) (ub : u < b) (av : a' < v) (vb : v < b')
    {φ χ : ℝ → ℝ} {α₁ α₂ α₁' α₂' : ℝ} {βl γl : ℝ → ℂ}
    (hβl : Continuous βl) (hγl : Continuous γl)
    (hφ : Clk2 βl A.pos a b α₁ α₂ φ) (hχ : Clk2 γl B.pos a' b' α₁' α₂' χ)
    (eβ : ∀ y ≤ min b t₁, βl y = β y + z) (eγ : ∀ y ≤ min b' t, γl y = γ y + z)
    (αT : α₂ < T) (αT' : α₂' < T')
    (H : ∀ s₀ t₀ u₀ v₀ : ℝ, s₀ < u₀ → u₀ ≤ T → t₀ < v₀ → v₀ ≤ T' →
      A.piece s₀ u₀ = B.piece t₀ v₀ → ∃ u v, u ≤ T ∧ v ≤ T' ∧ s₀ < u ∧ t₀ < v ∧
        A.piece s₀ u = B.piece t₀ v ∧ A.pos u = B.pos v ∧ (u = T ∨ v = T')) :
    ∃ u' v' ψ', u < u' ∧ u' ≤ t₁ ∧ v < v' ∧ v' ≤ t ∧ Clk2 β γ s u' s v' ψ' := by
  have hsv : s < v := by
    rw [← hψ.left, ← hψ.right]
    exact hψ.mono (left_mem_Icc.2 su.le) (right_mem_Icc.2 su.le) su
  obtain ⟨p, hp2⟩ : ∃ p, max s a < p ∧ p < u ∧ a' < ψ p := by
    have h1 : ∀ᶠ y in 𝓝[<] u, a' < ψ y := by
      have h2 : ContinuousWithinAt ψ (Iio u) u := by
        refine (hψ.cont u (right_mem_Icc.2 su.le)).mono_of_mem_nhdsWithin ?_
        exact mem_of_superset (Ioo_mem_nhdsLT su) Ioo_subset_Icc_self
      exact h2.eventually (lt_mem_nhds (hψ.right.symm ▸ av))
    have h3 : ∀ᶠ y in 𝓝[<] u, y ∈ Ioo (max s a) u := Ioo_mem_nhdsLT (max_lt su au)
    obtain ⟨p, q1, q2⟩ := (h1.and h3).exists
    exact ⟨p, q2.1, q2.2, q1⟩
  obtain ⟨hpa, hpu, hpa'⟩ := hp2
  have hsp : s ≤ p := (le_max_left _ _).trans hpa.le
  have hap : a ≤ p := (le_max_right _ _).trans hpa.le
  have hpv : ψ p < v := by
    rw [← hψ.right]
    exact hψ.mono ⟨hsp, hpu.le⟩ (right_mem_Icc.2 su.le) hpu
  have hφab : Icc p u ⊆ Icc a b := Icc_subset_Icc hap ub.le
  have hχab : Icc (ψ p) v ⊆ Icc a' b' := Icc_subset_Icc hpa'.le vb.le
  have hb0 : Continuous fun y => β y + z := hβ.add continuous_const
  have hg0 : Continuous fun y => γ y + z := hγ.add continuous_const
  have cA : Clk2 (fun y => β y + z) A.pos p u (φ p) (φ u) φ :=
    ⟨hφ.mono.mono hφab, hφ.cont.mono hφab, rfl, rfl, fun y hy =>
      (hφ.pos (hφab hy)).trans (eβ y (le_min (hy.2.trans ub.le) (hy.2.trans ut.le)))⟩
  have cB : Clk2 (fun y => γ y + z) B.pos (ψ p) v (χ (ψ p)) (χ v) χ :=
    ⟨hχ.mono.mono hχab, hχ.cont.mono hχab, rfl, rfl, fun y hy =>
      (hχ.pos (hχab hy)).trans (eγ y (le_min (hy.2.trans vb.le) (hy.2.trans vt.le)))⟩
  have cψ : Clk2 (fun y => β y + z) (fun y => γ y + z) p u (ψ p) v ψ :=
    ⟨(hψ.restrict hsp le_rfl).mono, (hψ.restrict hsp le_rfl).cont, rfl, hψ.right,
      fun y hy => congrArg (· + z) (hψ.pos ⟨hsp.trans hy.1, hy.2⟩)⟩
  have s0 : φ p < φ u := hφ.mono (hφab (left_mem_Icc.2 hpu.le))
    (hφab (right_mem_Icc.2 hpu.le)) hpu
  have t0 : χ (ψ p) < χ v := hχ.mono (hχab (left_mem_Icc.2 hpv.le))
    (hχab (right_mem_Icc.2 hpv.le)) hpv
  have hφuα : φ u ≤ α₂ := (hφ.maps (au.trans ub).le ⟨au.le, ub.le⟩).2
  have hχvα : χ v ≤ α₂' := (hχ.maps (av.trans vb).le ⟨av.le, vb.le⟩).2
  have hAB : A.piece (φ p) (φ u) = B.piece (χ (ψ p)) (χ v) := by
    have e1 := cA.piece hb0 hA.cont hpu
    have e2 := cB.piece hg0 hB.cont hpv
    have e3 := cψ.piece hb0 hg0 hpu
    show (bare A.pos).piece (φ p) (φ u) = (bare B.pos).piece (χ (ψ p)) (χ v)
    rw [← e1, ← e2, e3]
  obtain ⟨uu, vv, -, -, huu, hvv, hpiece, -, hend⟩ :=
    H _ _ _ _ s0 (hφuα.trans αT.le) t0 (hχvα.trans αT'.le) hAB
  obtain ⟨-, ρ, ρm, ρc, ρs, ρu, ρp⟩ := match_of_piece hA hB huu hvv hpiece
  obtain ⟨-, sg, sgm, sgc, sgs, sgu, sgp⟩ := match_of_piece hA hB s0 t0 hAB
  have huni : EqOn ρ sg (Icc (φ p) (min uu (φ u))) :=
    clk_unique (t := 0) hB (ρc.mono (Icc_subset_Icc_right (min_le_left _ _)))
      (sgc.mono (Icc_subset_Icc_right (min_le_right _ _))) (ρs.trans sgs.symm)
      (ρp.mono (Icc_subset_Icc_right (min_le_left _ _)))
      (sgp.mono (Icc_subset_Icc_right (min_le_right _ _)))
  have huu' : φ u < uu := by
    by_contra hcon
    have hle := not_lt.1 hcon
    have h1 : vv ≤ χ v := by
      have h2 := huni (x := uu) ⟨huu.le, le_min le_rfl hle⟩
      rw [← ρu, h2, ← sgu]
      exact sgm.monotoneOn ⟨huu.le, hle⟩ (right_mem_Icc.2 s0.le) hle
    rcases hend with h | h
    · linarith
    · linarith
  have hρu : ρ (φ u) = χ v := by
    rw [huni (x := φ u) ⟨s0.le, le_min huu'.le le_rfl⟩, sgu]
  -- a later point of the shared stretch, still inside both charts
  set mb := min b t₁ with hmb
  set mb' := min b' t with hmb'
  have humb : u < mb := lt_min ub ut
  have hvmb : v < mb' := lt_min vb vt
  have hφmb : φ u < φ mb := hφ.mono ⟨au.le, ub.le⟩ ⟨(au.trans humb).le, min_le_left _ _⟩ humb
  have hχmb : χ v < χ mb' := hχ.mono ⟨av.le, vb.le⟩ ⟨(av.trans hvmb).le, min_le_left _ _⟩ hvmb
  obtain ⟨w, hw1, hw2⟩ : ∃ w, ρ w < χ mb' ∧ w ∈ Ioo (φ u) (min uu (φ mb)) := by
    have h2 : ContinuousWithinAt ρ (Ioi (φ u)) (φ u) := by
      refine (ρc (φ u) ⟨s0.le, huu'.le⟩).mono_of_mem_nhdsWithin ?_
      exact mem_of_superset (Ioo_mem_nhdsGT huu') fun y hy => ⟨s0.le.trans hy.1.le, hy.2.le⟩
    have h1 : ∀ᶠ y in 𝓝[>] (φ u), ρ y < χ mb' :=
      h2.eventually (gt_mem_nhds (hρu.symm ▸ hχmb))
    have h3 : ∀ᶠ y in 𝓝[>] (φ u), y ∈ Ioo (φ u) (min uu (φ mb)) :=
      Ioo_mem_nhdsGT (lt_min huu' hφmb)
    exact (h1.and h3).exists
  have hwuu : w ≤ uu := hw2.2.le.trans (min_le_left _ _)
  have hwmb : w ≤ φ mb := hw2.2.le.trans (min_le_right _ _)
  have hρw : χ v < ρ w := hρu ▸ ρm ⟨s0.le, huu'.le⟩ ⟨s0.le.trans hw2.1.le, hwuu⟩ hw2.1
  -- the two times of the paths
  obtain ⟨u', hu', hu'w⟩ : ∃ y ∈ Icc u mb, φ y = w :=
    intermediate_value_Icc humb.le (hφ.cont.mono (Icc_subset_Icc au.le (min_le_left _ _)))
      ⟨hw2.1.le, hwmb⟩
  obtain ⟨v', hv', hv'w⟩ : ∃ y ∈ Icc v mb', χ y = ρ w :=
    intermediate_value_Icc hvmb.le (hχ.cont.mono (Icc_subset_Icc av.le (min_le_left _ _)))
      ⟨hρw.le, hw1.le⟩
  have huu1 : u < u' := by
    refine lt_of_le_of_ne hu'.1 fun e => ?_
    rw [← e] at hu'w; linarith [hw2.1]
  have hvv1 : v < v' := by
    refine lt_of_le_of_ne hv'.1 fun e => ?_
    rw [← e] at hv'w; linarith
  have hut : u' ≤ t₁ := hu'.2.trans (min_le_right _ _)
  have hvt : v' ≤ t := hv'.2.trans (min_le_right _ _)
  have h1ab : Icc u u' ⊆ Icc a b := Icc_subset_Icc au.le (hu'.2.trans (min_le_left _ _))
  have h2ab : Icc v v' ⊆ Icc a' b' := Icc_subset_Icc av.le (hv'.2.trans (min_le_left _ _))
  have dA : Clk2 (fun y => β y + z) A.pos u u' (φ u) w φ :=
    ⟨hφ.mono.mono h1ab, hφ.cont.mono h1ab, rfl, hu'w, fun y hy =>
      (hφ.pos (h1ab hy)).trans (eβ y (le_min ((h1ab hy).2) (hy.2.trans hut)))⟩
  have dB : Clk2 (fun y => γ y + z) B.pos v v' (χ v) (ρ w) χ :=
    ⟨hχ.mono.mono h2ab, hχ.cont.mono h2ab, rfl, hv'w, fun y hy =>
      (hχ.pos (h2ab hy)).trans (eγ y (le_min ((h2ab hy).2) (hy.2.trans hvt)))⟩
  have hsub : Icc (φ u) w ⊆ Icc (φ p) uu := Icc_subset_Icc s0.le hwuu
  have dρ : Clk2 A.pos B.pos (φ u) w (χ v) (ρ w) ρ :=
    ⟨ρm.mono hsub, ρc.mono hsub, hρu, rfl, ρp.mono hsub⟩
  have hnew : (bare fun y => β y + z).piece u u' = (bare fun y => γ y + z).piece v v' := by
    have e1 := dA.piece hb0 hA.cont huu1
    have e2 := dB.piece hg0 hB.cont hvv1
    have e3 := dρ.piece hA.cont hB.cont hw2.1
    rw [e1, e2, e3]
  have mb1 : Moves (fun y => β y + z) u u' := fun p q h1 h2 h3 hc =>
    mβ p q (su.le.trans h1) h2 (h3.trans hut) fun y hy => add_right_cancel (hc y hy)
  have mg1 : Moves (fun y => γ y + z) v v' := fun p q h1 h2 h3 hc =>
    mγ p q (hsv.le.trans h1) h2 (h3.trans hvt) fun y hy => add_right_cancel (hc y hy)
  rw [piece_rawSeg _ hb0, piece_rawSeg _ hg0] at hnew
  obtain ⟨τ, hτ⟩ := clk_of_cost hb0 hg0 huu1 hvv1 mb1 mg1 (cost_of_eq hnew)
  set ψ' : ℝ → ℝ := fun y => if y ≤ u then ψ y else τ y with hψ'
  have left : EqOn ψ' ψ (Icc s u) := fun y hy => if_pos hy.2
  have right : EqOn ψ' τ (Icc u u') := fun y hy => by
    rcases hy.1.eq_or_lt with h | h
    · subst h
      rw [hψ']; simp only [le_refl, if_true]
      rw [hψ.right, hτ.left]
    · exact if_neg (not_le.2 h)
  have hU : Icc s u' = Icc s u ∪ Icc u u' := (Icc_union_Icc_eq_Icc su.le huu1.le).symm
  refine ⟨u', v', ψ', huu1, hut, hvv1, hvt, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hU]
    exact (hψ.mono.congr left.symm).union (hτ.mono.congr right.symm)
      (isGreatest_Icc su.le) (isLeast_Icc huu1.le)
  · rw [hU]
    exact (hψ.cont.congr left).union_of_isClosed (hτ.cont.congr right) isClosed_Icc isClosed_Icc
  · rw [left (left_mem_Icc.2 su.le), hψ.left]
  · rw [right (right_mem_Icc.2 huu1.le), hτ.right]
  · intro y hy
    rw [hU] at hy
    rcases hy with hy | hy
    · show γ (ψ' y) = β y
      rw [left hy]; exact hψ.pos hy
    · show γ (ψ' y) = β y
      rw [right hy]; exact add_right_cancel (hτ.pos hy)

end IGBlueprint.PrintedIV
