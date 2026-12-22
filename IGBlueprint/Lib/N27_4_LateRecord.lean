import IGBlueprint.Lib.N27_4_DiskBase
import IGBlueprint.Lib.N27_4_LandingBefore
import IGBlueprint.Lib.N27_4_LandingMark
import IGBlueprint.Lib.N27_4_RecordTimes
import IGBlueprint.Lib.N27_4_LandingWindow
import IGBlueprint.Lib.N27_4_CapRatio

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary IGBlueprint.N27_4HeldCut
open QuantumZipper (Hbar fwdMapInv)
open QuantumZipper.RS (shiftDrive)

/-- Card 257. -/
theorem choose_late_record {k δ_col : ℝ} {e : Side} {g : GatePair} {p : CorridorNestSpec g δ_col}
    {Ψ : Fld p.obsWin → Curve × Curve} {w : Fld p.obsWin} {sx sy : ℝ≥0}
    {f : ℂ → ℂ} {α : ℂ → ℝ} {A B : Stage}
    (hsx : 0 < sx) (hsy : 0 < sy) (hsam : RefSample k e g p sx sy f α A B (Ψ w))
    {Q : Stage} {P : ℂ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₁ t₀ : ℝ}
    (hc : PocketCut e.opp.sign Q P f (fun v => value ((Ψ w).1.run v))
      (fun v => value ((Ψ w).2.run v)) X φ s₁ t₀)
    {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo t₀ 1)
    (he : value ((Ψ w).1.run s) = value ((Ψ w).2.run t))
    (ho : value ((Ψ w).1.run s) ∈ points p.obsWin)
    {D : SepDisk} {m l : ℝ} {K' : Set ℂ} {d : ℝ}
    (hv : D.valid) (hobs : D.cball ⊆ points p.obsWin)
    (hold : ∀ v ∈ Ioc (0 : ℝ) t₀, value ((Ψ w).2.run v) ∉ D.cball)
    (hm : m ∈ Ioo 0 s) (hl : l ∈ Ioo s 1)
    (hain : MapsTo (fun v => value ((Ψ w).1.run v)) (Icc m l) D.ball)
    (hd : 0 < d) (hP : MapsTo P (ball (Q.η (φ t)) d ∩ QuantumZipper.Hbar) (f '' K')) :
    let a := fun v => value ((Ψ w).1.run v)
    let b := fun v => value ((Ψ w).2.run v)
    ∃ (j : LocalRecSpec p) (s₀ t₁ ε : ℝ)
      (h : HeldCut e.opp.sign Q P f j.D.cball Set.univ a b X φ s₀ t₀ t₁),
      j.D = D ∧ localRec_sRec Ψ j w = s₀ ∧ localRec_tRec Ψ j w = t₁ ∧
      s₀ ≤ s ∧ t₁ ∈ Ioo t₀ 1 ∧ t ∈ Ico t₁ 1 ∧ (j.q_inc : ℝ) < t₁ ∧
      MapsTo a (Icc s₀ l) j.D.ball ∧ 0 < ε ∧
      MapsTo h.shore (shoreDisk (2*ε)) (f '' K') ∧
      (∀ u ∈ Icc (0 : ℝ) ((φ t : ℝ) - (φ t₁ : ℝ)),
        ‖loewnerTip (shiftDrive Q.toDrive.realDriver (φ t₁)) u‖ < capRatio*ε) := by
  intro a b
  have hx := RefSample.read_x hsam hsx
  have hy := RefSample.read_y hsam hsy
  have hfa := finite_of_half _ hx.2.1 hx.2.2.1
  have hfb := finite_of_half _ hy.2.1 hy.2.2.1
  have hbc : ContinuousOn b (Icc 0 1) := continuousOn_value_run _ hfb
  have hai : InjOn a (Icc 0 1) := fun u hu v hv h =>
    hx.1 hu hv (by rw [hfa u hu, hfa v hv]; exact congrArg pt h)
  have hφt : 0 < φ t := hc.φ_pos ht
  obtain ⟨ε, hε, L, hL, hwin⟩ := landing_window (e := e) hc.gen hc.cont hc.zero hc.life
    hc.simple hc.hits hφt hd capRatio_bounds.1
  have hφc : ContinuousAt φ t := hc.φ_cont.continuousAt (Ico_mem_nhds ht.1 ht.2)
  have hev : ∀ᶠ x in 𝓝[<] t, L < φ x ∧ x ∈ Ioo t₀ t :=
    ((hφc.eventually (lt_mem_nhds hL)).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT ht.1)
  obtain ⟨m', hLm, hm'⟩ := hev.exists
  obtain ⟨u, hu, v, hv', hab, hrec, r, hr, hgap⟩ :=
    landing_before hc hs ht he (l := m) (m := m') hm.2 hm'.2
  have hum : m' < u := (le_max_left _ _).trans_lt hu.1
  have hu0 : t₀ < u := (le_max_right _ _).trans_lt hu.1
  have hut : u ≤ t := hu.2
  have hu1 : u < 1 := hut.trans_lt ht.2
  have huI : u ∈ Ioo t₀ 1 := ⟨hu0, hu1⟩
  have hmv : m < v := (le_max_left _ _).trans_lt hv'.1
  have hvs : v ≤ s := hv'.2
  have hv0 : 0 < v := hm.1.trans hmv
  have hv1 : v < 1 := hvs.trans_lt hs.2
  have hLu : L < φ u := by
    exact hLm.trans (hc.φ_mono ⟨hm'.1.le, hm'.2.trans ht.2⟩ ⟨hu0.le, hu1⟩ hum)
  have hφu : φ u ≤ φ t :=
    hc.φ_mono.monotoneOn ⟨hu0.le, hu1⟩ ⟨ht.1.le, ht.2⟩ hut
  obtain ⟨hmaps, -, htip⟩ := hwin (φ u) ⟨hLu, hφu⟩ hrec.1 ⟨r, hr, hgap⟩
  have huI' : u ∈ Icc (0:ℝ) 1 := ⟨hc.t_mem.1.trans hu0.le, hu1.le⟩
  have hvI' : v ∈ Icc (0:ℝ) 1 := ⟨hv0.le, hv1.le⟩
  have h0I : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h₀ : b u ≠ a 0 := fun h => hv0.ne' (hai hvI' h0I (hab.trans h))
  have h₁ : b u ≠ a 1 := fun h => hv1.ne (hai hvI' h1I (hab.trans h))
  obtain ⟨q, hq, -, hqgap⟩ := landing_mark hc hbc huI h₀ h₁ hr hgap
  have hq0 : 0 < (q:ℝ) := hc.t_mem.1.trans_lt hq.1
  have hDH : D.cball ⊆ QuantumZipper.H := by
    intro z hz
    have h1 : dist z D.center ≤ (D.rad:ℝ) := hz
    have h2 : |(z - D.center).im| ≤ (D.rad:ℝ) := by
      refine (Complex.abs_im_le_norm _).trans ?_
      rwa [← dist_eq_norm]
    have h3 : (D.rad:ℝ) < D.center.im := by
      have h4 : (D.rad:ℝ) < (D.im:ℝ) := by exact_mod_cast hv.2.2.1
      exact h4
    change 0 < z.im
    rw [Complex.sub_im] at h2
    linarith [(abs_le.1 h2).1]
  let j : LocalRecSpec p := ⟨D, hv, hobs, ⟨(1, 0), Or.inl one_ne_zero⟩, q,
    ⟨hq0, hq.2.trans hu1⟩, 1, by norm_num, 0⟩
  have hvD : a v ∈ D.ball := hain ⟨hmv.le, hvs.trans hl.1.le⟩
  have hmem : b u ∈ j.D.cball := by
    rw [show b u = a v from hab.symm]
    have h1 : dist (a v) D.center < (D.rad:ℝ) := hvD
    change dist (a v) D.center ≤ (D.rad:ℝ)
    exact h1.le
  have hheld := hc.heldCut (K := j.D.cball) (S := Set.univ) (fun _ _ => mem_univ _)
    (isCompact_closedBall _ _) hDH hold (s₀ := v) (t₁ := u) ⟨hv0, hv1⟩ huI hab hmem
    ⟨q, ⟨hq.1.le, hq.2⟩, fun x hx h => by
      obtain ⟨y, hy, he'⟩ := h
      exact hqgap x ⟨hx.1.le, hx.2⟩ ⟨y, Ioo_subset_Icc_self hy, he'⟩⟩
  have hca : (Ψ w).1.run v = (Ψ w).2.run u := by
    rw [hfa v hvI', hfb u huI']; exact congrArg pt hab
  have hrt := record_times (Ψ := Ψ) (w := w) (j := j) (s := v) (t := u) ⟨hv0, hv1⟩
    ⟨hq.2, hu1⟩ hx.1 hca (fun x hx' h => by
      obtain ⟨y, hy, he'⟩ := h
      have hxI : x ∈ Icc (0:ℝ) 1 := ⟨hq0.le.trans hx'.1, hx'.2.le.trans hu1.le⟩
      refine hqgap x hx' ⟨y, hy, ?_⟩
      change value ((Ψ w).1.run y) = value ((Ψ w).2.run x)
      rw [he'])
  refine ⟨j, v, u, ε, hheld, rfl, hrt.2, hrt.1, hvs, huI, ⟨hut, ht.2⟩, hq.2,
    fun x hx => hain ⟨hmv.le.trans hx.1, hx.2⟩, hε, fun ζ hζ => ?_, htip⟩
  have hζH : ζ ∈ QuantumZipper.Hbar := hζ.1
  exact hP ⟨hmaps hζ, hheld.bdry_mem hζH⟩

end IGBlueprint.Lib.N27_4
