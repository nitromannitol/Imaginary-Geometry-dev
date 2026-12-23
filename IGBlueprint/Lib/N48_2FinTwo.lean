import IGBlueprint.Lib.N48_2FinScn
import IGBlueprint.Lib.N36_2FinBlo

/-!
# Node 48.2: the domain of a label in the pocket of the mark

`Tw`: the scene, and a contour `c'` with the opposite order of the marks. The disk `l'` of the future of `c'` at the mark `m` contains the
domain of the label. `Bb`: the chart of the domain, read in the coordinates of `l'`. `Tw.bank`: it leaves each compact set at the images of the
piece. `Tw.along`: its values there are finite, since the infinite point of `l'` is visited by the contour before the domain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Function
open scoped Real Classical
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_5Fin (Bank)
open IGBlueprint.Lib.N34_5Fin (Geo Sites wls)
open IGBlueprint.Lib.N36_2Fin (Lnk fw um fw_iff fw_lt fw_one fw_usr usr usr_mem usr_inv usr_lt_iff inv_nonneg vis Fit)

local notation "I" => unitInterval

/-- The scene with the opposite contour and the disk of the mark `m`. -/
structure Tw (k : ℝ) (q : ℕ → ℂ) (u : ℂ) (L R L' R' : ℕ → Ray) (c c' : Contour) (i m : ℕ) (l l' : Lens) (B : Curve) (ℓ : ℂ) : Prop
    extends Sc k q u L R c i m l B ℓ where
  geo' : Geo k q L' R' c'
  opn : ∀ a, points (c'.openSide (q a) .right) = points (c.openSide (q a) .left)
  fit' : Fit k (L' m) (R' m) l'
  dom' : ∃ x ∈ Dm l (q i) (B.byLabel ℓ), x ∈ points (l'.window (q m))

/-- The domain in the coordinates of the second disk. -/
def Bb (l l' : Lens) (z z' : ℂ) (A : Curve) (w : ℂ) : ℂ := invFunOn (localCoord (l'.chartAt z')) H (Ps l z A w)

theorem Lnk_lt {k : ℝ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {i : ℕ} {A : Curve} {f : SphereMap} {V : Set Sph} {g : I → I}
    (G : Geo k q L R c) (K : Lnk A f (fw c (q i)) V g) {a b : ℕ} (ha : c.through (q i) < c.through (q a)) (hb : c.through (q i) < c.through (q b))
    {s t : I} (hs : f (A.run s) = pt (q a)) (ht : f (A.run t) = pt (q b)) : s < t ↔ c.through (q a) < c.through (q b) := by
  rw [K.eq] at hs ht
  have h1 := (fw_iff G ha _).1 hs
  have h2 := (fw_iff G hb _).1 ht
  rw [← K.mono.lt_iff_lt, ← Subtype.coe_lt_coe, h1, h2]
  unfold um
  rw [usr_lt_iff (sub_nonneg.2 ha.le) (sub_nonneg.2 hb.le)]
  exact sub_lt_sub_iff_right _

namespace Tw
variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R L' R' : ℕ → Ray} {c c' : Contour} {i m : ℕ} {l l' : Lens} {B : Curve} {ℓ : ℂ}
variable (S : Tw k q u L R L' R' c c' i m l l' B ℓ)
include S

theorem opp (a b : ℕ) : c'.through (q a) < c'.through (q b) ↔ c.through (q b) < c.through (q a) := by
  rw [S.geo'.prj_act (N36_2Fin.site S.sites b) a, S.opn, left_eq S.geo S.sites a]
  obtain ⟨_, _, _, F, _, _⟩ := S.geo.world
  constructor
  · intro h
    by_contra hn
    exact h ⟨_, not_lt.1 hn, F.thru.val _ (mem_range_self b)⟩
  · rintro h ⟨r, hr, e⟩
    rw [F.once _ (mem_range_self b) r e] at hr
    exact absurd h (not_lt.2 hr)

theorem comp' : IsComp (points (c.openSide (q m) .left)) (points (l'.window (q m))) := by
  rw [← S.opn]; exact S.geo'.prj_comp m S.fit'.1

theorem conf' : IsConformalBijection (localCoord (l'.chartAt (q m))) H (points (l'.window (q m))) :=
  N43_5Fin.conf_of_ext (N36_2Fin.disk_data S.geo' S.fit'.1).1

theorem at_pt' {w : ℂ} (hw : w ∈ H) : l'.chartAt (q m) (pt w) = pt (localCoord (l'.chartAt (q m)) w) := by
  refine (N14_2Fin.pt_value_eq fun e => ?_).symm
  exact N36_2Fin.pole_vis (q m) (e ▸ (N36_2Fin.disk_data S.geo' S.fit'.1).1.1.2.2.1.mapsTo ⟨w, hw, rfl⟩)

/-- **The domain is in the second disk.** -/
theorem dom_in : Dm l (q i) (B.byLabel ℓ) ⊆ points (l'.window (q m)) := by
  obtain ⟨x, hx, hx'⟩ := S.dom'
  have h1 : IsPreconnected (Dm l (q i) (B.byLabel ℓ)) := by
    obtain ⟨z, -, e⟩ := S.dom_comp
    rw [e]; exact isPreconnected_connectedComponentIn
  have h2 := h1.subset_connectedComponentIn hx (S.dom_sub.trans inter_subset_right)
  obtain ⟨z, -, e⟩ := S.comp'
  rw [e] at hx' ⊢
  rwa [connectedComponentIn_eq hx']

theorem ps_mem {w : ℂ} (hw : w ∈ H) : Ps l (q i) (B.byLabel ℓ) w ∈ points (l'.window (q m)) := S.dom_in ⟨w, hw, rfl⟩

theorem bb_mem {w : ℂ} (hw : w ∈ H) : Bb l l' (q i) (q m) (B.byLabel ℓ) w ∈ H :=
  invFunOn_mem (S.conf'.2.surjOn (S.ps_mem hw))

theorem bb_eq {w : ℂ} (hw : w ∈ H) : localCoord (l'.chartAt (q m)) (Bb l l' (q i) (q m) (B.byLabel ℓ) w) = Ps l (q i) (B.byLabel ℓ) w :=
  invFunOn_eq (S.conf'.2.surjOn (S.ps_mem hw))

theorem bb_inj : InjOn (Bb l l' (q i) (q m) (B.byLabel ℓ)) H := fun w hw v hv e => by
  have h1 := S.bb_eq hw
  rw [e, S.bb_eq hv] at h1
  exact (S.conf_ps.2.injOn hv hw h1).symm

theorem bb_diff : DifferentiableOn ℂ (Bb l l' (q i) (q m) (B.byLabel ℓ)) H := by
  have h1 := InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H S.conf'
  exact h1.1.comp S.conf_ps.1 fun w hw => S.ps_mem hw

/-- **At the image of the piece, the chart leaves each compact set of the second disk.** -/
theorem bank {x : ℝ} (hx : x ∈ Ioo ((B.byLabel ℓ).endImage .left) ((B.byLabel ℓ).endImage .right)) :
    Bank H (Bb l l' (q i) (q m) (B.byLabel ℓ)) x := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_Ioo x hx
  have hsh : ∀ {w : ℂ}, w ∈ halfDisk r → w + (x : ℂ) ∈ H := fun hw => N43_5Fin.shift_mem hw.1 x
  refine ⟨r, hr, hr, S.bb_diff.comp (differentiableOn_id.add_const _) fun w hw => hsh hw,
    fun w hw v hv e => add_right_cancel (S.bb_inj (hsh hw) (hsh hv) e), fun w hw => S.bb_mem (hsh hw), fun y hy C hC hCc => ?_⟩
  obtain ⟨p, hp, hpn⟩ := S.toSc.mid (y := y + x) (hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_right, abs_lt]; exact hy))
  have hcl : IsClosed (pt '' (localCoord (l'.chartAt (q m)) '' C)) :=
    ((hCc.image_of_continuousOn (S.conf'.1.continuousOn.mono hC)).image OnePoint.continuous_coe).isClosed
  have hpC : p ∉ pt '' (localCoord (l'.chartAt (q m)) '' C) := by
    rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact hpn ⟨_, SphereTopology.isComp_subset S.comp' (S.conf'.2.mapsTo (hC hv)), rfl⟩
  have h1 : Tendsto (fun w : ℂ => w + (x : ℂ)) (𝓝[halfDisk r] (y : ℂ)) (𝓝[H] ((y + x : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with w hw using hsh hw⟩
    have h2 : Continuous fun w : ℂ => w + (x : ℂ) := by fun_prop
    rw [Complex.ofReal_add]
    exact (h2.tendsto _).mono_left nhdsWithin_le_nhds
  filter_upwards [(hp.comp h1).eventually (hcl.isOpen_compl.mem_nhds hpC), self_mem_nhdsWithin] with w h3 hw h4
  exact h3 ⟨_, ⟨_, h4, S.bb_eq (hsh hw)⟩, rfl⟩

/-- **The values at the images of the piece are finite.** -/
theorem along : Along (Bb l l' (q i) (q m) (B.byLabel ℓ)) (Ioo ((B.byLabel ℓ).endImage .left) ((B.byLabel ℓ).endImage .right)) := by
  refine along_of S.bb_diff S.bb_inj (fun w hw => S.bb_mem hw) (fun x hx => S.bank hx) fun x _ => ⟨1, one_pos, fun M => ?_⟩
  set A := B.byLabel ℓ with hA
  have hc := S.cut
  obtain ⟨_, _, W, -, -, -⟩ := S.geo.world
  obtain ⟨g, K⟩ := N36_2Fin.link S.geo S.walls
  obtain ⟨g', K'⟩ := N36_2Fin.link S.geo' S.fit'.1
  set A₀ := l.traversalOf (q i) (c.side (q i) .right) with hA₀
  set A₁ := l'.traversalOf (q m) (c'.side (q m) .right) with hA₁
  obtain ⟨-, -, -, -, -, d0⟩ := N36_2Fin.blockStep k u q L R c W.flow S.sites S.geo i l S.fit
  obtain ⟨-, -, -, -, -, d1⟩ := N36_2Fin.blockStep k u q L' R' c' W.flow S.sites S.geo' m l' S.fit'
  -- the chart is close to the identity, and the exterior contains the neighbourhood of infinity
  obtain ⟨C, hC, hnear⟩ := hc.near
  obtain ⟨Rb, hRb⟩ := (N29_4Fin.hull hc.valid 1).2.1.subset_closedBall 0
  set M₁ : ℝ := |x| + 1 + C with hM₁
  have hM₁0 : 0 < M₁ := by positivity
  have far : ∀ w ∈ H, ‖w - x‖ < 1 → ‖Fc A w‖ < M₁ := fun w hw hwx => by
    have h1 := hnear w hw
    have h2 : ‖Fc A w‖ ≤ ‖Fc A w - w‖ + ‖w - x‖ + ‖(x : ℂ)‖ := by
      have : Fc A w = (Fc A w - w) + (w - x) + x := by ring
      conv_lhs => rw [this]
      exact norm_add₃_le
    rw [Complex.norm_real, Real.norm_eq_abs] at h2
    linarith
  -- the curve of the first disk at small times
  have small : ∀ r > 0, ∃ δ > 0, δ ≤ 1 ∧ ∀ s ∈ I, s < δ → ∃ y : ℂ, A₀.run s = pt y ∧ ‖y‖ < r := fun r hr => by
    have h1 := N1_2.continuousOn_run A₀ 0 ⟨le_rfl, zero_le_one⟩
    have h2 : pt '' Metric.ball (0 : ℂ) r ∈ 𝓝 (A₀.run 0) := by
      rw [show A₀.run 0 = pt 0 from K.start]
      exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨0, Metric.mem_ball_self hr, rfl⟩
    obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhdsWithin_iff.1 (h1 h2)
    refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun s hs hsδ => ?_⟩
    obtain ⟨y, hy, e⟩ := h3 ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; exact hsδ.trans_le (min_le_left _ _), hs⟩
    exact ⟨y, e.symm, mem_ball_zero_iff.1 hy⟩
  obtain ⟨δ₁, hδ₁, hδ₁', hs₁⟩ := small M₁⁻¹ (inv_pos.2 hM₁0)
  obtain ⟨δ₂, hδ₂, hδ₂', hs₂⟩ := small (max Rb 0 + 1)⁻¹ (by positivity)
  -- a mark in the domain, visited early
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  obtain ⟨sa, ⟨a, ya, ⟨hya, hqa⟩, hsa⟩, hsd⟩ := Metric.mem_closure_iff.1
    (d0 (show min δ₁ δ₂ / 2 ∈ I from ⟨by positivity, by linarith [min_le_left δ₁ δ₂]⟩)) (min δ₁ δ₂ / 2) (half_pos hδ)
  rw [Real.dist_eq, abs_lt] at hsd
  have hsa0 : sa < min δ₁ δ₂ := by linarith [hsd.1]
  have hyR : Rb < ‖-ya⁻¹‖ := by
    obtain ⟨y, e, hy⟩ := hs₂ sa hsa.1 (hsa0.trans_le (min_le_right _ _))
    rw [hsa.2] at e
    rw [← OnePoint.coe_injective e] at hy
    have h1 : 0 < ‖ya‖ := norm_pos_iff.2 (N43_5Fin.ne_zero_of_H hya)
    rw [norm_neg, norm_inv]
    have h2 := (lt_inv_comm₀ h1 (by positivity)).1 hy
    linarith [le_max_left Rb 0]
  have hEx : -ya⁻¹ ∈ Ex A := by
    rw [hc.ex]
    refine ⟨inv_H hya, fun h => ?_⟩
    have := mem_closedBall_zero_iff.1 (hRb h)
    linarith
  obtain ⟨wa, hwa, ewa⟩ := hc.conf.2.surjOn hEx
  have eja : Jc A wa = ya := by show -(Fc A wa)⁻¹ = ya; rw [ewa, inv_neg, inv_inv, neg_neg]
  have hPa : Ps l (q i) A wa = q a := by
    have h1 := S.toSc.at_ps hwa
    rw [eja] at h1
    exact OnePoint.coe_injective (h1.symm.trans hqa)
  -- the same mark in the second disk
  obtain ⟨ta, hta, eta⟩ : pt (Bb l l' (q i) (q m) A wa) ∈ A₁.trace := by
    rw [K'.trace]; exact subset_closure ⟨_, S.bb_mem hwa, rfl⟩
  have hfa : l'.chartAt (q m) (A₁.run ta) = pt (q a) := by
    rw [eta, S.at_pt' (S.bb_mem hwa), S.bb_eq hwa, hPa]
  have hta1 : ta < 1 := by
    refine lt_of_le_of_ne hta.2 fun e => ?_
    rw [e, show A₁.run 1 = pole from K'.finish] at eta
    exact OnePoint.infty_ne_coe _ eta
  -- a mark visited later in the second disk, with large modulus
  obtain ⟨δ, hδ0, hδ1⟩ : ∃ δ > 0, ∀ s ∈ I, 1 - δ < s → ∀ v : ℂ, A₁.run s = pt v → M < ‖v‖ := by
    have h1 := N1_2.continuousOn_run A₁ 1 ⟨zero_le_one, le_rfl⟩
    have h2 : (pt '' Metric.closedBall 0 M)ᶜ ∈ 𝓝 (A₁.run 1) := by
      refine ((isCompact_closedBall 0 M).image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds ?_
      rw [show A₁.run 1 = pole from K'.finish]
      rintro ⟨v, -, e⟩
      exact OnePoint.coe_ne_infty _ e
    obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhdsWithin_iff.1 (h1 h2)
    refine ⟨δ, hδ, fun s hs hs' v hv => ?_⟩
    by_contra hn
    exact h3 ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.2], hs⟩
      ⟨v, mem_closedBall_zero_iff.2 (not_lt.1 hn), hv.symm⟩
  have hmx : max ta (1 - δ) < 1 := max_lt hta1 (by linarith)
  have hmx0 : 0 ≤ max ta (1 - δ) := hta.1.trans (le_max_left _ _)
  obtain ⟨tb, ⟨b, yb, ⟨hyb, hqb⟩, htb⟩, htd⟩ := Metric.mem_closure_iff.1
    (d1 (show (max ta (1 - δ) + 1) / 2 ∈ I from ⟨by linarith, by linarith⟩)) ((1 - max ta (1 - δ)) / 2) (by linarith)
  rw [Real.dist_eq, abs_lt] at htd
  have htb0 : max ta (1 - δ) < tb := by linarith [htd.2]
  refine ⟨yb, hyb, hδ1 tb htb.1 ((le_max_right _ _).trans_lt htb0) yb htb.2, fun w hw hwx e => ?_⟩
  -- the order of the two marks
  have hPb : Ps l (q i) A w = q b := by
    rw [← S.bb_eq hw, e]
    exact OnePoint.coe_injective ((S.at_pt' hyb).symm.trans hqb)
  have la' : c'.through (q m) < c'.through (q a) := N36_2Fin.later S.sites S.geo' S.fit'.1 (hPa ▸ S.ps_mem hwa)
  have lb' : c'.through (q m) < c'.through (q b) := N36_2Fin.later S.sites S.geo' S.fit'.1 (hPb ▸ S.ps_mem hw)
  have o1 := (Lnk_lt S.geo' K' la' lb' (s := ⟨ta, hta⟩) (t := ⟨tb, htb.1⟩) hfa
    (by show l'.chartAt (q m) (A₁.run tb) = _; rw [htb.2]; exact hqb)).1 (Subtype.mk_lt_mk.2 ((le_max_left _ _).trans_lt htb0))
  have o2 := (S.opp a b).1 o1
  have la : c.through (q i) < c.through (q a) :=
    N36_2Fin.later S.sites S.geo S.walls (hPa ▸ (S.toSc.dom_sub ⟨wa, hwa, rfl⟩).1)
  have lb : c.through (q i) < c.through (q b) :=
    N36_2Fin.later S.sites S.geo S.walls (hPb ▸ (S.toSc.dom_sub ⟨w, hw, rfl⟩).1)
  obtain ⟨sb, hsb, esb⟩ : pt (Jc A w) ∈ A₀.trace := by rw [K.trace]; exact subset_closure ⟨_, S.toSc.jc_mem hw, rfl⟩
  have o3 := (Lnk_lt S.geo K lb la (s := ⟨sb, hsb⟩) (t := ⟨sa, hsa.1⟩)
    (by show l.chartAt (q i) (A₀.run sb) = _; rw [esb, S.toSc.at_ps hw, hPb])
    (by show l.chartAt (q i) (A₀.run sa) = _; rw [hsa.2]; exact hqa)).2 o2
  have o3 : sb < sa := o3
  obtain ⟨y, ey, hy⟩ := hs₁ sb hsb ((o3.trans hsa0).trans_le (min_le_left _ _))
  rw [esb] at ey
  rw [← OnePoint.coe_injective ey] at hy
  have h1 := far w hw hwx
  have h2 : 0 < ‖Fc A w‖ := norm_pos_iff.2 (N43_5Fin.ne_zero_of_H (Fc_mem hc hw))
  have h3 : ‖Jc A w‖ = ‖Fc A w‖⁻¹ := by show ‖-(Fc A w)⁻¹‖ = _; rw [norm_neg, norm_inv]
  rw [h3, inv_lt_inv₀ h2 hM₁0] at hy
  linarith

end Tw
end IGBlueprint.Lib.N48_2Fin
