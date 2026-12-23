import IGBlueprint.Lib.N43_1FinWin
import IGBlueprint.S27ArrivalData

/-!
# Node 43.1: fresh arcs of one ray are represented by codes of the field

`Hits`: a curve has near its start an arc which is an end arc of the code from a seed `q j`, for a pair
of windows of the list inside a given open set. `ae_receiver`: with the short helpers of the frozen
27.3, almost surely every fresh arc of the receiver has this property in the strong form `RepF`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N28_2Fin (Fine IsPath arc arc_eq injOn_fresh low_alive)
open IGBlueprint.Lib.N25_6Fin (Alive posAt Walks)

local notation "I" => unitInterval

/-- The physical position of a ray. -/
def pos (U : Window) (z : ℂ) (γ : Ray) (t : ℝ) : ℂ := posAt (around U z) γ t + z

theorem trace_arc {α : ℝ → ℂ} {r v : ℝ} (h : r ≤ v) (hα : ContinuousOn α (Icc r v)) :
    (arc α r v).trace = pt '' (α '' Icc r v) := by
  rw [arc_eq h hα, N15_3G1Cut.trace_ofRaw]
  ext w
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨_, ⟨r + (v - r) * x, ⟨?_, ?_⟩, rfl⟩, rfl⟩
    · nlinarith [x.2.1]
    · nlinarith [x.2.2]
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rcases h.eq_or_lt with rfl | hlt
    · refine ⟨0, ?_⟩
      show pt (α (r + (r - r) * ((0 : I) : ℝ))) = _
      rw [sub_self, zero_mul, add_zero, le_antisymm hy.2 hy.1]
    · refine ⟨⟨(y - r) / (v - r), div_nonneg (sub_nonneg.2 hy.1) (sub_pos.2 hlt).le,
        (div_le_one (sub_pos.2 hlt)).2 (sub_le_sub_right hy.2 _)⟩, ?_⟩
      show pt (α (r + (v - r) * ((y - r) / (v - r)))) = _
      rw [mul_div_cancel₀ _ (sub_pos.2 hlt).ne', add_sub_cancel]

theorem arc_congr {α β : ℝ → ℂ} {r v : ℝ} (h : r ≤ v) (he : EqOn α β (Icc r v)) :
    arc α r v = arc β r v := by
  refine N6_3.ofFun_congr fun x hx => ?_
  show pt (α _) = pt (β _)
  rw [he ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩]

/-- The closed past of a path as a compact connected set. -/
theorem Trk.past {β : ℝ → ℂ} {z : ℂ} {T : ℝ} (h : Trk β z T) :
    IsCompact (insert z (β '' Iic T)) ∧ IsConnected (insert z (β '' Iic T)) := by
  have h1 := N30_1PrefixParts.range_prefixRaw h.cont h.bot
  have hc : Continuous fun u : I => N30_1PrefixParts.prefixParam β z T u :=
    (N30_1PrefixParts.continuousOn_prefixParam h.cont h.bot).domRestrict
  have h2 : range (fun u : I => N30_1PrefixParts.prefixParam β z T u) = insert z (β '' Iic T) := by
    have h3 : pt '' range (fun u : I => N30_1PrefixParts.prefixParam β z T u) =
        pt '' insert z (β '' Iic T) := by
      rw [← h1, ← range_comp]; rfl
    exact (image_injective.2 OnePoint.coe_injective) h3
  rw [← h2]
  exact ⟨isCompact_range hc, isConnected_range hc⟩

theorem RepF.mono {O O' : Set Sph} {c e : Curve} (h : RepF O c e) (hO : O ⊆ O') : RepF O' c e := by
  obtain ⟨h1, s, t, t', h2, h3⟩ := h
  exact ⟨h1, s, t, t', ⟨h2.hs, h2.ht, h2.ht', h2.le, h2.inO.trans hO, h2.ne0, h2.ne1,
    h2.inO'.trans hO, h2.ne0', h2.eq⟩, h3⟩

/-- One curve is represented by a code of the list. -/
def Hits (R : Set Sph → Curve → Curve → Prop) {ι : Type} (p : Seed) (c : ℝ) (q : ℕ → ℂ)
    (w : ι → Window × Window) {U : Window} (h : Fld U) (O D : Set ℂ) (A : Curve) : Prop :=
  ∃ j l, q j ∈ points (w l).1 ∧ closure (points (w l).2) ⊆ D ∧
    R (pt '' O) A (codeO p (q j) c (w l).1 (w l).2 (restrictField (w l).2 h))

section Det

variable {U : Window} {z : ℂ} {γ : Ray} {k θ : ℝ}

theorem ray_pos_eq (h : Fine (around U z) γ) {t : ℝ} (ht : t ∈ Alive (around U z) γ) :
    (Passage.ray U z γ k θ).pos t = pos U z γ t := h.pos_eq ht

theorem ray_alive : (Passage.ray U z γ k θ).I = Alive (around U z) γ := rfl

theorem trk_alive {p : Seed} (hr : Rg p (around U z) γ) {t : ℝ} (ht : t ∈ Alive (around U z) γ) :
    Trk (pos U z γ) z t := by
  obtain ⟨n, hn⟩ := ht
  exact (trk_level hr z hn).1

/-- **A confined helper gives a representing code.** -/
theorem repF_of_helper {U' : Window} {z' : ℂ} {γ' : Ray} {p : Seed} {k' : ℝ}
    (fa : Fine (around U z) γ) (fb : Fine (around U' z') γ') (rb : Rg p (around U' z') γ')
    {r u v : ℝ} (hru : r < u) (huv : u < v) {O D : Set ℂ} (hOD : O ⊆ D)
    (hf : (Passage.ray U z γ k θ).freshInterval r v) (hO : pos U z γ '' Icc r u ⊆ O)
    (hDv : pos U z γ '' Icc r v ⊆ D)
    (hh : (Passage.ray U z γ k θ).confinedHelper (Passage.ray U' z' γ' k θ) k' r u v O) :
    ∃ K : Set ℂ, IsCompact K ∧ IsConnected K ∧ z' ∈ K ∧ K ⊆ D ∧
      ∀ W : Window, K ⊆ points W → ∀ c, Reads U' z' γ' W c →
        RepF (pt '' O) (arc (pos U z γ) r v) c := by
  obtain ⟨s, hs, t, ht, w, hw, htw, hbO, hag, hbf, hdis⟩ := hh
  have hsv : s < v := hs.2.trans huv
  have ea : ∀ x ∈ Icc r v, (Passage.ray U z γ k θ).pos x = pos U z γ x := fun x hx =>
    ray_pos_eq fa (hf.2.1 hx)
  have hlow : ∀ x ≤ w, x ∈ Alive (around U' z') γ' := fun x hx => low_alive hw hx
  have eb : ∀ x ≤ w, (Passage.ray U' z' γ' k θ).pos x = pos U' z' γ' x := fun x hx =>
    ray_pos_eq fb (hlow x hx)
  have ca : ContinuousOn (pos U z γ) (Icc r v) :=
    (((fa.isPath (p := .flow k 0 0) (θ := θ) (j := 0)).cont.mono hf.2.1).congr fun x hx => (ea x hx).symm)
  have tw := trk_alive rb hw
  have harc : arc (pos U z γ) s v = arc (pos U' z' γ') t w := by
    have h1 : arc (Passage.ray U z γ k θ).pos s v = arc (Passage.ray U' z' γ' k θ).pos t w := hag.1
    rwa [arc_congr hsv.le fun x hx => ea x ⟨hs.1.le.trans hx.1, hx.2⟩,
      arc_congr htw.le fun x hx => eb x hx.2] at h1
  have him : pos U z γ '' Icc s v = pos U' z' γ' '' Icc t w := by
    have h1 := congrArg Curve.trace harc
    rw [trace_arc hsv.le (ca.mono (Icc_subset_Icc hs.1.le le_rfl)),
      trace_arc htw.le (tw.cont.mono Icc_subset_Iic_self)] at h1
    exact (image_injective.2 OnePoint.coe_injective) h1
  have hearl : ∀ x ≤ t, pos U' z' γ' x ∈ O := fun x hx => hbO (subset_closure
    ⟨x, ⟨hlow x (hx.trans htw.le), hx⟩, eb x (hx.trans htw.le)⟩)
  have hzO : z' ∈ O := hbO (fb.seed_mem (p := .flow k 0 0) (θ := θ) (j := 0) ht)
  obtain ⟨K1, K2⟩ := tw.past
  refine ⟨insert z' (pos U' z' γ' '' Iic w), K1, K2, mem_insert _ _, ?_, ?_⟩
  · refine insert_subset (hOD hzO) ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases le_total x t with h1 | h1
    · exact hOD (hearl x h1)
    · have : pos U' z' γ' x ∈ pos U z γ '' Icc s v := by rw [him]; exact ⟨x, ⟨h1, hx⟩, rfl⟩
      exact hDv (image_mono (Icc_subset_Icc hs.1.le le_rfl) this)
  · rintro W hKW c ⟨T, hT, -, hTW, hK, rfl⟩
    have hwT : w ≤ T := by
      by_contra hlt
      exact hTW (hKW (mem_insert_of_mem _ ⟨T, (not_le.1 hlt).le, rfl⟩))
    have hbi : InjOn (pos U' z' γ') (Icc t w) := (injOn_fresh hbf).congr fun x hx => eb x hx.2
    refine repF_arc (s := s) (t := t) (w := w) hK hs.1 hsv htw hwT ca
      ((injOn_fresh hf).congr ea) ?_ ?_ hzO harc hbi ?_ ?_
    · exact (image_mono (Icc_subset_Icc le_rfl hs.2.le)).trans hO
    · rintro _ ⟨x, hx, rfl⟩; exact hearl x hx
    · intro y hy h1
      have h2 : posAt (around U' z') γ' y = 0 := by
        have h3 : posAt (around U' z') γ' y + z' = z' := h1.symm
        simpa using h3
      exact fb.ne_zero (hlow y hy.2) h2
    · intro x hx y hy h1
      refine disjoint_left.1 hdis ⟨x, ⟨hlow x (hx.le.trans htw.le), hx⟩, eb x (hx.le.trans htw.le)⟩ ?_
      rw [show pos U' z' γ' x = pos U' z' γ' y from h1]
      have h2 : pos U' z' γ' y ∈ pos U z γ '' Icc s v := by rw [him]; exact ⟨y, hy, rfl⟩
      obtain ⟨x', hx', h3⟩ := h2
      rw [← h3, ← ea x' ⟨hs.1.le.trans hx'.1, hx'.2⟩]
      exact subset_closure ⟨x', ⟨hf.2.1 ⟨hs.1.le.trans hx'.1, hx'.2⟩, hx'.2⟩, rfl⟩

end Det

section Law

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k θ : ℝ} {b : Background} {z : ℕ → ℂ}
  {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}

/-- **Fresh arcs of the receiver are represented by codes from the other seeds.** -/
theorem ae_receiver (hS : ShortHelpers k) (hF : ∃ F, PlaneVersion (.flow k 0 0) F)
    (hO : OrdinaryFamily b k P z (fun _ => θ) h γ) (hd : denseList b.U fun i => z (i + 1))
    {ι : Type} [Countable ι] {w : ι → Window × Window} (hw : Basis (points b.U) w) :
    ∀ᵐ x ∂P, Fine (around b.U (z 0)) (γ x 0) ∧ Rg (.flow k 0 0) (around b.U (z 0)) (γ x 0) ∧
      ∀ r v, (Passage.ray b.U (z 0) (γ x 0) k θ).freshInterval r v →
        ∀ O D : Set ℂ, IsOpen O → IsOpen D → pos b.U (z 0) (γ x 0) r ∈ O →
          pos b.U (z 0) (γ x 0) '' Icc r v ⊆ D → D ⊆ points b.U →
          Hits RepF (.flow k 0 0) (θ * (Seed.flow k 0 0).σ) (fun i => z (i + 1)) w (h x) O D
            (arc (pos b.U (z 0) (γ x 0)) r v) := by
  have hk := hO.1
  have hp : (Seed.flow k 0 0).good := N26_1Fin.flow_good k hk
  have hb : b.fits (.flow k 0 0) := hO.2.1
  have hs := hO.2.2.2.2.1
  have h1 : ∀ᵐ x ∂P, ∀ i, Fine (around b.U (z i)) (γ x i) := ae_all_iff.2 fun i =>
    N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 hp (show (Seed.flow k 0 0).q < 4 from hk.2) hb (hs i)
  have h2 : ∀ᵐ x ∂P, ∀ i, Rg (.flow k 0 0) (around b.U (z i)) (γ x i) := ae_all_iff.2 fun i =>
    ae_rg_one hp hb (hs i)
  have h3 : ∀ᵐ x ∂P, ∀ i l, z i ∈ points (w l).1 → Reads b.U (z i) (γ x i) (w l).1
      (codeO (.flow k 0 0) (z i) (θ * (Seed.flow k 0 0).σ) (w l).1 (w l).2 (restrictField (w l).2 (h x))) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun l => ?_
    by_cases hz : z i ∈ points (w l).1
    · filter_upwards [code_sample hp hF hb (hs i) hz (hw.pair l).c1 (hw.pair l).c2 (hw.pair l).ins
        ((hw.pair l).inside subset_rfl)] with x hx _
      exact hx
    · exact ae_of_all _ fun x hx => absurd hx hz
  filter_upwards [h1, h2, h3, hS b P z θ h γ hO hd] with x x1 x2 x3 x4
  refine ⟨x1 0, x2 0, fun r v hf O D hOo hDo hrO hDv hDU => ?_⟩
  have hrv := hf.1
  have ea : ∀ y ∈ Icc r v, (Passage.ray b.U (z 0) (γ x 0) k θ).pos y = pos b.U (z 0) (γ x 0) y :=
    fun y hy => ray_pos_eq (x1 0) (hf.2.1 hy)
  have ca : ContinuousOn (pos b.U (z 0) (γ x 0)) (Icc r v) :=
    ((((x1 0).isPath (p := .flow k 0 0) (θ := θ) (j := 0)).cont.mono hf.2.1).congr fun y hy =>
      (ea y hy).symm)
  have hOD : IsOpen (O ∩ D) := hOo.inter hDo
  have hrOD : pos b.U (z 0) (γ x 0) r ∈ O ∩ D := ⟨hrO, hDv ⟨r, ⟨le_rfl, hrv.le⟩, rfl⟩⟩
  obtain ⟨u, hu1, hu2, hu3⟩ : ∃ u, r < u ∧ u < v ∧ pos b.U (z 0) (γ x 0) '' Icc r u ⊆ O ∩ D := by
    have h4 := ca r ⟨le_rfl, hrv.le⟩ (hOD.mem_nhds hrOD)
    obtain ⟨ε, hε, h5⟩ := Metric.mem_nhdsWithin_iff.1 h4
    refine ⟨min (r + ε / 2) ((r + v) / 2), lt_min (by linarith) (by linarith),
      (min_le_right _ _).trans_lt (by linarith), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    refine h5 ⟨?_, hy.1, (hy.2.trans (min_le_right _ _)).trans (by linarith)⟩
    have h6 := hy.2.trans (min_le_left _ _)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1]
  have hr' : O ∩ D ∈ 𝓝 ((Passage.ray b.U (z 0) (γ x 0) k θ).pos r) := by
    rw [ea r ⟨le_rfl, hrv.le⟩]; exact hOD.mem_nhds hrOD
  obtain ⟨i, hi, hh⟩ := x4 r u v hu1 hu2 hf (O ∩ D) hr'
  obtain ⟨K, K1, K2, K3, K4, K5⟩ := repF_of_helper (x1 0) (x1 i) (x2 i) hu1 hu2 inter_subset_right hf hu3
    hDv hh
  obtain ⟨l, l1, l2⟩ := hw.ex K D K1 K2 hDo K4 hDU
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  refine ⟨j, l, l1 K3, l2, ?_⟩
  exact (K5 _ l1 _ (x3 (j + 1) l (l1 K3))).mono (image_mono inter_subset_left)

end Law

end IGBlueprint.Lib.N43_1Fin
