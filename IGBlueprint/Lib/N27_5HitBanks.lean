import IGBlueprint.Lib.N27_5CaptureDefs
import IGBlueprint.Lib.N27_5RunsHelper
import IGBlueprint.Lib.N27_5_BankStep
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N4_1CorrH
import IGBlueprint.Lib.N21_2FieldSequence

/-! 27.5, capture: a fresh marked point of a view which appears on a
list is also hit by an auxiliary ray, with the same local read. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint.Lib.N27_3

/-- Reading on a sheet and then restricting is reading on the smaller
window. -/
theorem read_restrict {U O V : Window} (l : Sheet) (p : Seed)
    (ho : l.«over» O) (hu : O ≤ U) (hv : V ≤ O) (h : Fld U) :
    restrictField V (l.field O p h) = l.field V p h := by
  unfold Sheet.field
  rw [N4_1.restrictField_add hv, N21_2.restrictField_trans hv hu,
    N4_1.restrictField_regular hv]
  have hc : ContinuousOn (l.insertion p) (points O) := by
    have := ho.1.continuousOn
    exact (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn this)).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn this))
  exact hc.locallyIntegrableOn O.isOpen.measurableSet

theorem over_mono {l : Sheet} {O V : Window} (ho : l.«over» O) (hv : V ≤ O) :
    l.«over» V :=
  ⟨ho.1.mono hv, fun w hw => ho.2 w (hv hw)⟩

/-- The covering projection does not see the branch of the logarithm. -/
theorem line_pos_eq {Ω : Type} [MeasurableSpace Ω] (d : View Ω) (x : Ω) (m : ℤ) :
    (d.line x m).pos = (d.line x 0).pos := by
  have h : ∀ (j : ℤ) (w : ℂ), Complex.exp (deck j w) = Complex.exp w := by
    intro j w
    have h1 : Complex.exp (fullTurn * j * Complex.I) = 1 := by
      rw [show (fullTurn : ℂ) * j * Complex.I = j * (2 * π * Complex.I) by
        unfold fullTurn; push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I j
    rw [deck, Complex.exp_add, h1, mul_one]
  funext t
  show Complex.exp (deck m _) + _ = Complex.exp (deck 0 _) + _
  rw [h, h]

/-- Two lifted arguments of the same secants, matched once, are matched
everywhere on the triangle. -/
theorem lifted_const {S : Set (ℝ × ℝ)} (hS : IsPreconnected S) {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) {v : ℝ × ℝ → ℂ}
    (ha : ∀ p ∈ S, ArgOf (f p) (v p)) (hb : ∀ p ∈ S, ArgOf (g p) (v p))
    {p q : ℝ × ℝ} (hp : p ∈ S) (hq : q ∈ S) : f p - g p = f q - g q := by
  have hint : ∀ r ∈ S, ∃ n : ℤ, f r - g r = n * (2 * π) := by
    intro r hr
    have h1 := (ha r hr).2
    have h2 := (hb r hr).2
    have hn : (‖v r‖ : ℂ) ≠ 0 := by
      simpa using (ha r hr).1
    have h3 : cis (f r) = cis (g r) := mul_left_cancel₀ hn (h1.symm.trans h2)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    linarith
  have key : ∀ p ∈ S, ∀ q ∈ S, f p - g p < f q - g q → False := by
    intro p hp q hq hlt
    obtain ⟨n, hn⟩ := hint p hp
    obtain ⟨m, hm⟩ := hint q hq
    have hnm : n < m := by
      rw [hn, hm] at hlt
      exact_mod_cast lt_of_mul_lt_mul_right hlt (by positivity)
    have hstep : f p - g p + 2 * π ≤ f q - g q := by
      have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
      rw [hn, hm]
      nlinarith [Real.pi_pos]
    have hmid : f p - g p + π ∈ Icc (f p - g p) (f q - g q) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    obtain ⟨r, hr, hre⟩ := hS.intermediate_value hp hq (hf.sub hg) hmid
    change f r - g r = f p - g p + π at hre
    obtain ⟨j, hj⟩ := hint r hr
    rw [hj, hn] at hre
    have h4 : ((2 * j : ℤ) : ℝ) * π = ((2 * n + 1 : ℤ) : ℝ) * π := by
      push_cast
      linarith
    have h5 : (2 * j : ℤ) = 2 * n + 1 := by
      exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero h4
    omega
  rcases lt_trichotomy (f p - g p) (f q - g q) with h | h | h
  · exact (key p hp q hq h).elim
  · exact h
  · exact (key q hq p hp h).elim

theorem secant_preconnected (I : Set ℝ) (hI : Convex ℝ I) :
    IsPreconnected (secantDomain I) := by
  refine Convex.isPreconnected ?_
  intro x hx y hy a b ha hb hab
  refine ⟨hI hx.1 hy.1 ha hb hab, hI hx.2.1 hy.2.1 ha hb hab, ?_⟩
  show a * x.1 + b * y.1 < a * x.2 + b * y.2
  have h1 := hx.2.2
  have h2 := hy.2.2
  rcases ha.lt_or_eq with ha' | ha'
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 ha')
      (mul_le_mul_of_nonneg_left h2.le hb)
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp [← ha', h2]

/-- Along a common curve a matched arrival has a pair of earlier times, as close
as wanted, at which the offsets agree. -/
theorem matched_pair {k : ℝ} {a u : Passage} {s w l r l' r' : ℝ} {φ : ℝ → ℝ}
    (hφ : Corr a u l r l' r' φ) (hls : l < s) (hsr : s < r) (hw : φ s = w)
    (hm : a.matchedIn u k s w) {J : Set ℝ} (hJ : J ∈ 𝓝 s) :
    ∃ t x : ℝ, t ∈ J ∧ x ∈ J ∧ t < x ∧
      a.offset + chi k * a.arg t x = u.offset + chi k * u.arg (φ t) (φ x) := by
  obtain ⟨u1, -, v1, -, hu1, hv1, hag⟩ := hm
  have hφs : ContinuousAt φ s := hφ.cont.continuousAt (Icc_mem_nhds hls hsr)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hJ (Ioo_mem_nhds hls hsr))
  rw [Real.ball_eq_Ioo] at hball
  set K : Set ℝ := Ioo (s-δ) (s+δ) with hK
  have hKlr : K ⊆ Icc l r := fun x hx => Ioo_subset_Icc_self (hball hx).2
  have hsK : s ∈ K := ⟨by linarith, by linarith⟩
  have hmono : StrictMonoOn φ K := hφ.mono.mono hKlr
  have hpos : ∀ x ∈ K, u.pos (φ x) = a.pos x := fun x hx => (hφ.pos x (hKlr hx)).symm
  have hφlt : ∀ᶠ y in 𝓝[<] s, v1 < φ y :=
    (hφs.eventually (eventually_gt_nhds (hw ▸ hv1 : v1 < φ s))).filter_mono
      nhdsWithin_le_nhds
  have h1 : ∀ᶠ y in 𝓝[<] s, y ∈ K ∧ u1 < y :=
    (((eventually_gt_nhds (by linarith : s-δ < s)).and
      (eventually_gt_nhds hu1)).filter_mono nhdsWithin_le_nhds).mp
      (eventually_nhdsWithin_of_forall fun y hy h =>
        ⟨⟨h.1, lt_trans (show y < s from hy) (by linarith)⟩, h.2⟩)
  obtain ⟨x, ⟨hxK, hxu⟩, hxv, hxs⟩ :=
    (h1.and (hφlt.and self_mem_nhdsWithin)).exists
  replace hxs : x < s := hxs
  have hφxw : φ x < w := hw ▸ hmono hxK hsK hxs
  have hev := hag.2 x ⟨hxu.le, hxs.le⟩ (φ x) ⟨hxv.le, hφxw.le⟩ (hpos x hxK).symm
  have hφx : ContinuousAt φ x :=
    hφ.cont.continuousAt (Icc_mem_nhds (hball hxK).2.1 (hball hxK).2.2)
  have hT : Tendsto (fun t => ((t, φ t), (x, φ x))) (𝓝[<] x)
      (𝓝 ((x, φ x), (x, φ x))) :=
    (((continuousAt_id.prodMk hφx).prodMk continuousAt_const).tendsto).mono_left
      nhdsWithin_le_nhds
  have h2 : ∀ᶠ t in 𝓝[<] x, t ∈ K ∧ u1 < t ∧ v1 < φ t := by
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    have hKx : ∀ᶠ t in 𝓝 x, t ∈ K := Ioo_mem_nhds hxK.1 hxK.2
    exact hKx.and ((eventually_gt_nhds hxu).and (hφx.eventually (eventually_gt_nhds hxv)))
  obtain ⟨t, ht, ⟨htK, htu, htv⟩, htx⟩ :=
    ((hT.eventually hev).and (h2.and self_mem_nhdsWithin)).exists
  replace htx : t < x := htx
  have hφt : φ t < φ x := hmono htK hxK htx
  refine ⟨t, x, (hball htK).1, (hball hxK).1, htx, ?_⟩
  exact ht ⟨htu.le, (htx.trans hxs).le⟩ ⟨htv.le, (hφt.trans hφxw).le⟩
    ⟨hxu.le, hxs.le⟩ ⟨hxv.le, hφxw.le⟩ htx hφt (hpos t htK).symm (hpos x hxK).symm

/-- Two passages which carry the same curve and have pairs of times with equal
offsets near a time have the same local read there. -/
theorem same_read_of_pairs {k : ℝ} {a u : Passage} {s w l r l' r' : ℝ} {φ : ℝ → ℝ}
    (hφ : Corr a u l r l' r' φ) (hls : l < s) (hsr : s < r) (hw : φ s = w)
    (haI : OrdConnected a.I) (hac : ContinuousOn a.pos a.I)
    (huI : OrdConnected u.I) (huc : ContinuousOn u.pos u.I)
    (hlr : Icc l r ⊆ a.I) (hlr' : Icc l' r' ⊆ u.I)
    (ha : a.localArc s) (hu : u.localArc w)
    (hP : ∀ J ∈ 𝓝 s, ∃ t x : ℝ, t ∈ J ∧ x ∈ J ∧ t < x ∧
      a.offset + chi k * a.arg t x = u.offset + chi k * u.arg (φ t) (φ x)) :
    SameRead k a u s w := by
  obtain ⟨d, hd, -, -, -, hsa⟩ := ha
  obtain ⟨d', hd', -, -, -, hsu⟩ := hu
  have hsint : s ∈ Ioo l r := ⟨hls, hsr⟩
  have hφs : ContinuousAt φ s := hφ.cont.continuousAt (Icc_mem_nhds hls hsr)
  have hN : Ioo l r ∩ Ioo (s-d) (s+d) ∩ φ ⁻¹' Ioo (w-d') (w+d') ∈ 𝓝 s := by
    refine inter_mem (inter_mem (Ioo_mem_nhds hls hsr)
      (Ioo_mem_nhds (by linarith) (by linarith))) ?_
    exact hφs.preimage_mem_nhds (hw ▸ Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN
  rw [Real.ball_eq_Ioo] at hball
  set J : Set ℝ := Ioo (s-δ) (s+δ) with hJ
  have hJlr : J ⊆ Icc l r := fun x hx => Ioo_subset_Icc_self (hball hx).1.1
  have hsJ : s ∈ J := ⟨by linarith, by linarith⟩
  have hmono : StrictMonoOn φ J := hφ.mono.mono hJlr
  have hcont : ContinuousOn φ J := hφ.cont.mono hJlr
  have hmaps : MapsTo φ J u.I := fun x hx => hlr' (hφ.maps (by linarith) (hJlr hx))
  have hpos : ∀ x ∈ J, u.pos (φ x) = a.pos x := fun x hx => (hφ.pos x (hJlr hx)).symm
  refine ⟨haI, hac, huI, huc, J, Ioo_mem_nhds (by linarith) (by linarith),
    hJlr.trans hlr, φ, hw, hmaps, hmono, hcont, hpos, ?_⟩
  -- the difference of the two lifted arguments is constant
  set S := secantDomain J with hS
  have hSc : IsPreconnected S := secant_preconnected J (convex_Ioo _ _)
  have hSa : S ⊆ secantDomain (Icc (s-d) (s+d)) := fun p hp =>
    ⟨Ioo_subset_Icc_self (hball hp.1).1.2, Ioo_subset_Icc_self (hball hp.2.1).1.2, hp.2.2⟩
  have hmapS : MapsTo (Prod.map φ φ) S (secantDomain (Icc (w-d') (w+d'))) := fun p hp =>
    ⟨Ioo_subset_Icc_self (hball hp.1).2, Ioo_subset_Icc_self (hball hp.2.1).2,
      hmono hp.1 hp.2.1 hp.2.2⟩
  have hfc : ContinuousOn (Function.uncurry a.arg) S := hsa.1.mono hSa
  have hgc : ContinuousOn (fun p : ℝ × ℝ => u.arg (φ p.1) (φ p.2)) S := by
    have h1 : ContinuousOn (Prod.map φ φ) S :=
      (hcont.comp continuousOn_fst fun p hp => hp.1).prodMk
        (hcont.comp continuousOn_snd fun p hp => hp.2.1)
    exact hsu.1.comp h1 hmapS
  have hfa : ∀ p ∈ S, ArgOf (a.arg p.1 p.2) (a.pos p.2 - a.pos p.1) := fun p hp =>
    hsa.2 p (hSa hp)
  have hga : ∀ p ∈ S, ArgOf (u.arg (φ p.1) (φ p.2)) (a.pos p.2 - a.pos p.1) := by
    intro p hp
    have := hsu.2 _ (hmapS hp)
    simp only [Prod.map_fst, Prod.map_snd] at this
    rwa [hpos _ hp.1, hpos _ hp.2.1] at this
  -- one pair where the offsets match
  obtain ⟨t, x, htJ, hxJ, htx', hzero⟩ := hP J (Ioo_mem_nhds (by linarith) (by linarith))
  have htx : (t, x) ∈ S := ⟨htJ, hxJ, htx'⟩
  intro i hi j hj hij
  have hc := lifted_const (f := Function.uncurry a.arg)
    (g := fun p => u.arg (φ p.1) (φ p.2)) hSc hfc hgc
    (v := fun p => a.pos p.2 - a.pos p.1) hfa hga
    (show (i, j) ∈ S from ⟨hi, hj, hij⟩) htx
  change a.arg i j - u.arg (φ i) (φ j) = a.arg t x - u.arg (φ t) (φ x) at hc
  have h3 : a.arg i j = u.arg (φ i) (φ j) + (a.arg t x - u.arg (φ t) (φ x)) := by
    linarith
  rw [h3]
  linear_combination hzero

/-- A matched arrival between two passages which carry the same curve is
a local coincidence of their reads. -/
theorem same_read {k : ℝ} {a u : Passage} {s w l r l' r' : ℝ} {φ : ℝ → ℝ}
    (hφ : Corr a u l r l' r' φ) (hls : l < s) (hsr : s < r) (hw : φ s = w)
    (haI : OrdConnected a.I) (hac : ContinuousOn a.pos a.I)
    (huI : OrdConnected u.I) (huc : ContinuousOn u.pos u.I)
    (hlr : Icc l r ⊆ a.I) (hlr' : Icc l' r' ⊆ u.I)
    (ha : a.localArc s) (hu : u.localArc w) (hm : a.matchedIn u k s w) :
    SameRead k a u s w :=
  same_read_of_pairs hφ hls hsr hw haI hac huI huc hlr hlr' ha hu fun _ hJ =>
    matched_pair hφ hls hsr hw hm hJ

/-- Matched arrivals shortly before a time suffice. -/
theorem same_read_near {k : ℝ} {a u : Passage} {s w l r l' r' : ℝ} {φ : ℝ → ℝ}
    (hφ : Corr a u l r l' r' φ) (hls : l < s) (hsr : s < r) (hw : φ s = w)
    (haI : OrdConnected a.I) (hac : ContinuousOn a.pos a.I)
    (huI : OrdConnected u.I) (huc : ContinuousOn u.pos u.I)
    (hlr : Icc l r ⊆ a.I) (hlr' : Icc l' r' ⊆ u.I)
    (ha : a.localArc s) (hu : u.localArc w)
    (hm : ∃ᶠ s' in 𝓝[<] s, a.matchedIn u k s' (φ s')) :
    SameRead k a u s w := by
  refine same_read_of_pairs hφ hls hsr hw haI hac huI huc hlr hlr' ha hu fun J hJ => ?_
  have h1 : ∀ᶠ s' in 𝓝 s, J ∈ 𝓝 s' := eventually_mem_nhds_iff.2 hJ
  have h2 : ∀ᶠ s' in 𝓝 s, s' ∈ Ioo l r := Ioo_mem_nhds hls hsr
  obtain ⟨s', hm', hJs, hs'⟩ :=
    (hm.and_eventually ((h1.and h2).filter_mono nhdsWithin_le_nhds)).exists
  exact matched_pair hφ hs'.1 hs'.2 rfl hm' hJs

/-- The disk of the test lies in the helper disk and in the window of the view. The
helper disk itself need not lie in that window. A helper which draws a stretch of
the line is matched with it at every fresh marked time of the stretch. -/
theorem hitBanks_core {Ω : Type} [MeasurableSpace Ω] {k : ℝ} (hk : flowing k) (hB : Banks k)
    (P : Measure Ω) (hp : IsProbabilityMeasure P)
    {O D U : Window} (hU : Disk U) (hDsubU : D ≤ U) (hDO : D ≤ O) (d : View Ω) (hd : d.valid P k O) (m : ℤ)
    {z : List2} {θ : Fin 2 → ℝ} {μ : Measure (Fld U × Draw)} {Q : Kernel (Fld U) Draw}
    (he : Ensemble k U z θ μ Q) (i : Fin 2) :
    ∃ A : Set Ω, ∃ B : Set (Fld U × Draw),
      (∀ᵐ x ∂P, x ∈ A) ∧ (∀ᵐ f ∂diskLaw0 U, ∀ᵐ y ∂Q f, (f,y) ∈ B) ∧
      ∀ x ∈ A, ContinuousOn (d.line x m).pos (d.line x m).I ∧
        ∀ f y, (f,y) ∈ B → restrictField D f = restrictField D (d.read O x) →
          ∀ s, Appears D U (z i) y i (d.line x m) s →
            ∃ (j n : ℕ) (l r l' r' : ℝ) (φ : ℝ → ℝ), let u := auxRay k U z θ y (i, j, n)
              l < s ∧ s < r ∧ Icc l r ⊆ (d.line x m).I ∧ Icc l' r' ⊆ u.I ∧
              Corr (d.line x m) u l r l' r' φ ∧ (∀ w ∈ Ioo l' r', u.fresh w) ∧
              OrdConnected (d.line x m).I ∧ OrdConnected u.I ∧ ContinuousOn u.pos u.I ∧
              ∀ s' ∈ Ioo l r, (d.line x m).fresh s' → (d.line x m).pos s' ∈ points D →
                d.l.marked d.b.U (d.γ x) s' m →
                  (d.line x m).matchedIn u k s' (φ s') := by
  obtain ⟨hf, hQ, hμ, -⟩ := he
  obtain ⟨-, hfits, hprob, hh, hsam, -⟩ := hf
  have hsf : SFinite (diskLaw0 U) := by
    by_contra h
    have h0 : μ = 0 := by rw [hμ]; exact Measure.compProd_of_not_sfinite _ _ h
    have h1 : μ univ = 1 := measure_univ
    rw [h0] at h1
    simp at h1
  set bg : Background := Background.proper U (fun _ => 0) with hbg
  have htop : bg.U ≠ ⊤ := by
    intro e
    obtain ⟨c, r, -, hc⟩ := hU
    change U = ⊤ at e
    have hu : points U = univ := by rw [e]; rfl
    have hb : Bornology.IsBounded (univ : Set ℂ) := by
      rw [← hu, hc]; exact isBounded_ball
    exact NormedSpace.unbounded_univ ℝ ℂ hb
  have hpg : (Seed.flow k 0 0).good := by
    refine ⟨hk.1, ?_⟩
    simp [Seed.flow]
    linarith [hk.2]
  have hq : (Seed.flow k 0 0).q < 4 := by simpa [Seed.flow] using hk.2
  have hOb : O ≤ d.b.U := hd.2.2.2.2.2.1
  have hover : d.l.«over» O := hd.2.2.2.2.2.2
  -- the auxiliary samples are regular
  have hreg : ∀ c : ℕ × ℕ,
      Exhausts (around U (z i c.1)) (exhauster (around U (z i c.1))) ∧
      ∀ᵐ p ∂μ, RayReg (around U (z i c.1)) (p.2 (i, c.1, c.2)) ∧
        ∀ s, Ray.live (around U (z i c.1)) (p.2 (i, c.1, c.2)) s →
          Complex.exp (Ray.logPath (around U (z i c.1)) (p.2 (i, c.1, c.2)) s) + z i c.1
            = Ray.atPoint U (z i c.1) (p.2 (i, c.1, c.2)) s := by
    intro c
    have h1 := ae_rayReg hpg hq hfits (hsam (i, c.1, c.2))
    refine ⟨h1.1, h1.2.and ?_⟩
    exact sample_tip hk hfits htop (hsam (i, c.1, c.2))
  -- countably many disks, samples and sheets
  let ce : ℕ → ℂ := TopologicalSpace.denseSeq ℂ
  let Good : (ℕ × ℚ) × (ℕ × ℕ) → Prop := fun c =>
    0 < (c.1.2 : ℝ) ∧ closedBall (ce c.1.1) (c.1.2 : ℝ) ⊆ points D ∧
      z i c.2.1 ∉ closedBall (ce c.1.1) (c.1.2 : ℝ)
  have main : ∀ c : ((ℕ × ℚ) × (ℕ × ℕ)) × ℤ, ∃ A : Set Ω, ∃ B : Set (Fld U × Draw),
      (∀ᵐ x ∂P, x ∈ A) ∧ (∀ᵐ p ∂μ, p ∈ B) ∧ (Good c.1 → ∀ x ∈ A, ∀ p ∈ B,
        restrictField D p.1 = restrictField D (d.read O x) →
        ∀ s w, (d.line x m).fresh s → (d.line x m).pos s ∈ ball (ce c.1.1.1) (c.1.1.2 : ℝ) →
          d.l.marked d.b.U (d.γ x) s m →
          (auxRay k U z θ p.2 (i, c.1.2.1, c.1.2.2)).fresh w →
          (d.line x m).pos s = (auxRay k U z θ p.2 (i, c.1.2.1, c.1.2.2)).pos w →
          turnLog (ce c.1.1.1) (z i c.1.2.1) c.1.1.2 c.2
              (Ray.atPoint U (z i c.1.2.1) (p.2 (i, c.1.2.1, c.1.2.2)) w)
            = Ray.logPath (around U (z i c.1.2.1)) (p.2 (i, c.1.2.1, c.1.2.2)) w →
          (d.line x m).sameIn (auxRay k U z θ p.2 (i, c.1.2.1, c.1.2.2)) s w →
          (d.line x m).matchedIn (auxRay k U z θ p.2 (i, c.1.2.1, c.1.2.2)) k s w) := by
    rintro ⟨c, j'⟩
    by_cases hc : Good c
    swap
    · exact ⟨univ, univ, ae_of_all _ fun _ => mem_univ _,
        ae_of_all _ fun _ => mem_univ _, fun h => (hc h).elim⟩
    set V : Window := win (ball (ce c.1.1) (c.1.2 : ℝ)) with hVdef
    have hVp : points V = ball (ce c.1.1) (c.1.2 : ℝ) := isOpen_ball.interior_eq
    have hVD : V ≤ D := by
      intro w hw
      have : w ∈ ball (ce c.1.1) (c.1.2 : ℝ) := hVp ▸ hw
      exact hc.2.1 (ball_subset_closedBall this)
    have hVU : V ≤ U := hVD.trans hDsubU
    have hVO : V ≤ O := hVD.trans hDO
    let vb : View (Fld U × Draw) := ⟨bg, .flow k 0 0,
      ⟨z i c.2.1, turnLog (ce c.1.1) (z i c.2.1) c.1.2 j'⟩, θ i, Prod.fst,
      fun p => p.2 (i, c.2.1, c.2.2)⟩
    have hva : d.valid P k V :=
      ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hVO.trans hOb,
        over_mono hover hVO⟩
    have hvb : vb.valid μ k V :=
      ⟨hpg, rfl, hfits, hh, hsam (i, c.2.1, c.2.2), hVU, turnLog_over hc.2.2 j'⟩
    obtain ⟨A, B, hA, hB', hAB⟩ := hB P μ V d vb hp hprob hva hvb
    refine ⟨A, B, hA, hB', fun _ x hx p hp' hread s w hfr hpos hmark hfr' hmeet hmb => ?_⟩
    have hread' : d.read V x = vb.read V p := by
      have h1 : d.read V x = restrictField V (d.read O x) :=
        (read_restrict d.l d.p hover hOb hVO (d.h x)).symm
      have h2 : vb.read V p = restrictField V p.1 := by
        show Sheet.field vb.l V (.flow k 0 0) p.1 = restrictField V p.1
        unfold Sheet.field
        rw [flow_insertion hk, N25_2.regular_zero, add_zero]
      rw [h1, h2, ← N21_2.restrictField_trans hVD hDO (d.read O x), ← hread,
        N21_2.restrictField_trans hVD hDsubU]
    have h0 : ∀ v : ℂ, deck 0 v = v := fun v => by simp [deck]
    exact (hAB x hx p hp' hread' m 0 s w ⟨hfr, hfr', hmeet⟩ (hVp.symm ▸ hpos) hmark
      (hmb.trans (h0 _).symm)).1
  choose A B hA hB' hAB using main
  have hline := N27_5.line_regular hk P O d hd
  refine ⟨{x | LineReg d x ∧ ∀ c, x ∈ A c},
    {p | (∀ c : ℕ × ℕ, RayReg (around U (z i c.1)) (p.2 (i, c.1, c.2)) ∧
        ∀ s, Ray.live (around U (z i c.1)) (p.2 (i, c.1, c.2)) s →
          Complex.exp (Ray.logPath (around U (z i c.1)) (p.2 (i, c.1, c.2)) s) + z i c.1
            = Ray.atPoint U (z i c.1) (p.2 (i, c.1, c.2)) s) ∧ ∀ c, p ∈ B c},
    hline.and (ae_all_iff.2 hA), ?_, ?_⟩
  · have h1 : ∀ᵐ p ∂μ, (∀ c : ℕ × ℕ, RayReg (around U (z i c.1)) (p.2 (i, c.1, c.2)) ∧
        ∀ s, Ray.live (around U (z i c.1)) (p.2 (i, c.1, c.2)) s →
          Complex.exp (Ray.logPath (around U (z i c.1)) (p.2 (i, c.1, c.2)) s) + z i c.1
            = Ray.atPoint U (z i c.1) (p.2 (i, c.1, c.2)) s) ∧ ∀ c, p ∈ B c :=
      (ae_all_iff.2 fun c => (hreg c).2).and (ae_all_iff.2 hB')
    rw [hμ] at h1
    haveI := hQ
    exact Measure.ae_ae_of_ae_compProd h1
  · rintro x ⟨hlr, hxA⟩
    have hIm : (d.line x m).I = (d.line x 0).I := rfl
    have hcont : ContinuousOn (d.line x m).pos (d.line x m).I := by
      rw [line_pos_eq d x m, hIm]
      exact hlr.1
    refine ⟨hcont, fun f y hfy hread s₀ happ => ?_⟩
    obtain ⟨hyreg, hyB⟩ := hfy
    obtain ⟨l, r, hls₀, hsr₀, hlrI, hinj, j, n, e, hruns⟩ := happ
    set a := d.line x m with ha
    set u := auxRay k U z θ y (i, j, n) with hu
    obtain ⟨hlive, l', r', hl'r', hI', -, hpiece, hfresh⟩ :=
      runs_helper (A := D) (z := z i j) (v := y (i, j, n)) (hreg (j, n)).1
        (hyreg (j, n)).1 k (θ i) hruns
    change N27_1.liveSample u (z i j) at hlive
    change Icc l' r' ⊆ u.I at hI'
    change u.piece l' r' = a.piece l r at hpiece
    change ∀ w ∈ Ioo l' r', u.fresh w at hfresh
    have hlr0 : (l : ℝ) < r := hls₀.trans hsr₀
    have hac : ContinuousOn a.pos (Icc (l : ℝ) r) := hcont.mono hlrI
    have huc : ContinuousOn u.pos u.I := hlive.2.2.2.1
    have hm : Moving u l' r' := fun w hw => (hlive.2.2.2.2.2 w (hI' hw)).2
    obtain ⟨φ, hφ⟩ := corr_of_piece_eq hlr0 hl'r' hac hinj (huc.mono hI') hm hpiece.symm
    have haI : OrdConnected a.I := by
      refine ⟨fun p _ q hq v hv => ?_⟩
      exact hlr.2.1 q hq hv.2
    have huI : OrdConnected u.I := by
      refine ⟨fun p _ q hq v hv => ?_⟩
      exact hlive.2.2.1 q hq hv.2
    refine ⟨j, n, l, r, l', r', φ, hls₀, hsr₀, hlrI, hI', hφ, hfresh, haI, huI, huc, ?_⟩
    rintro s ⟨hls, hsr⟩ hfr hpos hmark
    have hsIcc : s ∈ Icc (l : ℝ) r := ⟨hls.le, hsr.le⟩
    set w := φ s with hw
    have hwI : w ∈ Ioo l' r' :=
      ⟨hφ.left ▸ hφ.mono (left_mem_Icc.2 hlr0.le) hsIcc hls,
        hφ.right ▸ hφ.mono hsIcc (right_mem_Icc.2 hlr0.le) hsr⟩
    have hwu : w ∈ u.I := hI' (Ioo_subset_Icc_self hwI)
    have hufr : u.fresh w := hfresh w hwI
    have hmeet : a.pos s = u.pos w := hφ.pos s hsIcc
    have hupos : u.pos w
        = Complex.exp (Ray.logPath (around U (z i j)) (y (i, j, n)) w) + z i j := by
      show Complex.exp (deck 0 _) + _ = _
      simp [deck]
    have hz : a.pos s ≠ z i j := by
      rw [hmeet, hupos]
      intro h
      exact Complex.exp_ne_zero _ (add_eq_right.1 h)
    -- a rational disk around the meeting point
    obtain ⟨c, hc, hmem⟩ : ∃ c : ℕ × ℚ, Good (c, (j, n)) ∧
        a.pos s ∈ ball (ce c.1) (c.2 : ℝ) := by
      have hopen : IsOpen (points D ∩ {z i j}ᶜ) := D.isOpen.inter isOpen_compl_singleton
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hopen (a.pos s) ⟨hpos, hz⟩
      obtain ⟨N, hN⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt
        (a.pos s) (show (0:ℝ) < ε/4 by positivity)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show ε/4 < ε/2 by linarith)
      have hcl : closedBall (ce N) (q : ℝ) ⊆ ball (a.pos s) ε := by
        intro v hv
        rw [mem_closedBall] at hv
        rw [mem_ball]
        have h1 : dist (ce N) (a.pos s) < ε/4 := by rw [dist_comm]; exact hN
        linarith [dist_triangle v (ce N) (a.pos s)]
      refine ⟨(N, q), ⟨?_, fun v hv => (hsub (hcl hv)).1,
        fun hv => (hsub (hcl hv)).2 rfl⟩, ?_⟩
      · exact lt_trans (by positivity) hq1
      · exact mem_ball.2 (hN.trans hq1)
    -- the branch of the logarithm at the meeting point
    have hat : Complex.exp (Ray.logPath (around U (z i j)) (y (i, j, n)) w) + z i j
        = Ray.atPoint U (z i j) (y (i, j, n)) w := (hyreg (j, n)).2 w hwu
    have hatmem : Ray.atPoint U (z i j) (y (i, j, n)) w ∈ ball (ce c.1) (c.2 : ℝ) := by
      rw [← hat, ← hupos, ← hmeet]
      exact hmem
    obtain ⟨j', hj'⟩ := turnLog_branch hc.2.2 hatmem hat
    have hsame : a.sameIn u s w := by
      have hφls : Corr a u l s l' w φ := by
        have hsub : Icc (l : ℝ) s ⊆ Icc (l : ℝ) r := Icc_subset_Icc_right hsr.le
        refine ⟨hφ.mono.mono hsub, hφ.cont.mono hsub, hφ.left, rfl, ?_,
          fun v hv => hφ.pos v (hsub hv)⟩
        have h := intermediate_value_Icc hls.le (hφ.cont.mono hsub)
        rw [hφ.left] at h
        exact h
      refine ⟨l, hlrI (left_mem_Icc.2 hlr0.le), l', hI' (left_mem_Icc.2 hl'r'.le),
        hls, hwI.1, ?_⟩
      exact piece_eq_of_corr hls hwI.1 hφls (hac.mono (Icc_subset_Icc_right hsr.le))
        (huc.mono ((Icc_subset_Icc_right hwI.2.le).trans hI'))
    exact hAB ((( c, (j, n)), j')) hc x (hxA _) (f, y) (hyB _) hread s w hfr hmem
      hmark hufr hmeet hj' hsame

/-- Fresh marked times shortly before the time of the hit suffice. -/
theorem hitBanks_near {Ω : Type} [MeasurableSpace Ω] {k : ℝ} (hk : flowing k) (hB : Banks k)
    (P : Measure Ω) (hp : IsProbabilityMeasure P)
    {O D U : Window} (hU : Disk U) (hDsubU : D ≤ U) (hDO : D ≤ O) (d : View Ω) (hd : d.valid P k O) (m : ℤ)
    {z : List2} {θ : Fin 2 → ℝ} {μ : Measure (Fld U × Draw)} {Q : Kernel (Fld U) Draw}
    (he : Ensemble k U z θ μ Q) (i : Fin 2) :
    ∃ A : Set Ω, ∃ B : Set (Fld U × Draw),
      (∀ᵐ x ∂P, x ∈ A) ∧ (∀ᵐ f ∂diskLaw0 U, ∀ᵐ y ∂Q f, (f,y) ∈ B) ∧
      ∀ x ∈ A, ContinuousOn (d.line x m).pos (d.line x m).I ∧
        ∀ f y, (f,y) ∈ B → restrictField D f = restrictField D (d.read O x) →
          ∀ s, (d.line x m).localArc s → (d.line x m).pos s ∈ points D →
            (∃ᶠ s' in 𝓝[<] s, (d.line x m).fresh s' ∧ d.l.marked d.b.U (d.γ x) s' m) →
            Appears D U (z i) y i (d.line x m) s →
              HitCopy k U z θ y i (d.line x m) s := by
  obtain ⟨A, B, hA, hB', hAB⟩ := hitBanks_core hk hB P hp hU hDsubU hDO d hd m he i
  refine ⟨A, B, hA, hB', fun x hx => ⟨(hAB x hx).1, fun f y hfy hread s hloc hpos hfr happ => ?_⟩⟩
  obtain ⟨j, n, l, r, l', r', φ, hls, hsr, hlrI, hI', hφ, hfresh, haI, huI, huc, hm⟩ :=
    (hAB x hx).2 f y hfy hread s happ
  have hlr0 : l < r := hls.trans hsr
  have hsIcc : s ∈ Icc l r := ⟨hls.le, hsr.le⟩
  have hwI : φ s ∈ Ioo l' r' :=
    ⟨hφ.left ▸ hφ.mono (left_mem_Icc.2 hlr0.le) hsIcc hls,
      hφ.right ▸ hφ.mono hsIcc (right_mem_Icc.2 hlr0.le) hsr⟩
  have hcs : ContinuousAt (d.line x m).pos s :=
    ((hAB x hx).1.mono hlrI).continuousAt (Icc_mem_nhds hls hsr)
  have h1 : ∀ᶠ s' in 𝓝[<] s, s' ∈ Ioo l r ∧ (d.line x m).pos s' ∈ points D :=
    (Filter.Eventually.and (Ioo_mem_nhds hls hsr)
      (hcs.eventually (D.isOpen.mem_nhds hpos))).filter_mono nhdsWithin_le_nhds
  exact ⟨j, n, φ s, hfresh _ hwI, (hφ.pos s hsIcc).symm,
    same_read_near hφ hls hsr rfl haI (hAB x hx).1 huI huc hlrI hI' hloc (hfresh _ hwI).1
      ((hfr.and_eventually h1).mono fun s' h => hm s' h.2.1 h.1.1 h.2.2 h.1.2)⟩

theorem hitBanks_local {Ω : Type} [MeasurableSpace Ω] {k : ℝ} (hk : flowing k) (hB : Banks k)
    (P : Measure Ω) (hp : IsProbabilityMeasure P)
    {O D U : Window} (hU : Disk U) (hDsubU : D ≤ U) (hDO : D ≤ O) (d : View Ω) (hd : d.valid P k O) (m : ℤ)
    {z : List2} {θ : Fin 2 → ℝ} {μ : Measure (Fld U × Draw)} {Q : Kernel (Fld U) Draw}
    (he : Ensemble k U z θ μ Q) (i : Fin 2) :
    ∃ A : Set Ω, ∃ B : Set (Fld U × Draw),
      (∀ᵐ x ∂P, x ∈ A) ∧ (∀ᵐ f ∂diskLaw0 U, ∀ᵐ y ∂Q f, (f,y) ∈ B) ∧
      ∀ x ∈ A, ContinuousOn (d.line x m).pos (d.line x m).I ∧
        ∀ f y, (f,y) ∈ B → restrictField D f = restrictField D (d.read O x) →
          ∀ s, (d.line x m).fresh s → (d.line x m).pos s ∈ points D →
            d.l.marked d.b.U (d.γ x) s m → Appears D U (z i) y i (d.line x m) s →
              HitCopy k U z θ y i (d.line x m) s := by
  obtain ⟨A, B, hA, hB', hAB⟩ := hitBanks_core hk hB P hp hU hDsubU hDO d hd m he i
  refine ⟨A, B, hA, hB', fun x hx => ⟨(hAB x hx).1, fun f y hfy hread s hfr hpos hmark happ => ?_⟩⟩
  obtain ⟨j, n, l, r, l', r', φ, hls, hsr, hlrI, hI', hφ, hfresh, haI, huI, huc, hm⟩ :=
    (hAB x hx).2 f y hfy hread s happ
  have hlr0 : l < r := hls.trans hsr
  have hsIcc : s ∈ Icc l r := ⟨hls.le, hsr.le⟩
  have hwI : φ s ∈ Ioo l' r' :=
    ⟨hφ.left ▸ hφ.mono (left_mem_Icc.2 hlr0.le) hsIcc hls,
      hφ.right ▸ hφ.mono hsIcc (right_mem_Icc.2 hlr0.le) hsr⟩
  exact ⟨j, n, φ s, hfresh _ hwI, (hφ.pos s hsIcc).symm,
    same_read hφ hls hsr rfl haI (hAB x hx).1 huI huc hlrI hI' hfr.1 (hfresh _ hwI).1
      (hm s ⟨hls, hsr⟩ hfr hpos hmark)⟩

theorem hitBanks {Ω : Type} [MeasurableSpace Ω] {k : ℝ} (hk : flowing k) (hB : Banks k)
    (P : Measure Ω) (hp : IsProbabilityMeasure P)
    {O D U : Window} (hD : Disk D) (hU : Disk U) (hDU : insideCompactly D U)
    (hUO : insideCompactly U O) (d : View Ω) (hd : d.valid P k O) (m : ℤ)
    {z : List2} {θ : Fin 2 → ℝ} {μ : Measure (Fld U × Draw)} {Q : Kernel (Fld U) Draw}
    (he : Ensemble k U z θ μ Q) (i : Fin 2) :
    ∃ A : Set Ω, ∃ B : Set (Fld U × Draw),
      (∀ᵐ x ∂P, x ∈ A) ∧ (∀ᵐ f ∂diskLaw0 U, ∀ᵐ y ∂Q f, (f,y) ∈ B) ∧
      ∀ x ∈ A, ContinuousOn (d.line x m).pos (d.line x m).I ∧
        ∀ f y, (f,y) ∈ B → restrictField D f = restrictField D (d.read O x) →
          ∀ s, (d.line x m).fresh s → (d.line x m).pos s ∈ points D →
            d.l.marked d.b.U (d.γ x) s m → Appears D U (z i) y i (d.line x m) s →
              HitCopy k U z θ y i (d.line x m) s := by
  exact hitBanks_local hk hB P hp hU (fun _ hw => hDU.2 (subset_closure hw))
    (fun _ hw => hUO.2 (subset_closure (hDU.2 (subset_closure hw)))) d hd m he i

end IGBlueprint.Lib.N27_5
