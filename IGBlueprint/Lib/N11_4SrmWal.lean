import IGBlueprint.Lib.N11_4SrmCom
import IGBlueprint.Lib.N11_4SdoFlk

/-! # Node 11.4, the middle of a walk: the piece of the wall

`Wl`: the two times of a curve from the end `e` which lies on the wall near `e`: the levels `ρ` and `ℓ < ρ`. `wl_of`: they exist.
`wl_eq`: the piece between them is that of the ray. `wl_ray`: for the ray it is cut out by `after` and `through`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Srm

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn
open IGBlueprint.Lib.N11_4Sdj (mem_I seg_move level_closed)
open IGBlueprint.Lib.N11_4Srb
open IGBlueprint.Lib.N12_2Fin (tip near_iff level_iff level_near on_wall meets ray_unique)

local notation "I" => unitInterval

variable {e : End} {s : Side} {a b : Curve} {ρ ℓ θ τ θ' τ' : ℝ}

/-- A dilation keeps the wall. -/
theorem dil_ray (s : Side) {r : ℝ} (hr : 0 < r) {q : Sph} (hq : q ∈ closure s.physicalRay) : dilation r q ∈ closure s.physicalRay := by
  have h : dilation r q ∈ ((alongRay s).map (dilation r)).trace := by
    rw [N62_6Fin.trace_map' (N17_2Rev.continuous_dilation hr).continuousOn, N11_4Sdy.ray_tr]
    exact mem_image_of_mem _ hq
  rwa [N7_4Fin.ray_dil s hr, N11_4Sdy.ray_tr] at h

/-- **The times on the wall.** -/
structure Wl (e : End) (s : Side) (ρ ℓ : ℝ) (a : Curve) (θ τ : ℝ) : Prop where
  θ0 : 0 < θ
  lt : θ < τ
  τ1 : τ < 1
  at₁ : a.run θ ∈ extendedLevel e ρ
  at₂ : a.run τ ∈ extendedLevel e ℓ
  ray : ∀ u ∈ Icc 0 τ, a.run u ∈ closure s.physicalRay
  near₁ : ∀ u ∈ Ico 0 θ, a.run u ∈ e.near ρ
  near₂ : ∀ u ∈ Ico 0 τ, a.run u ∈ e.near ℓ
  far₁ : ∀ u ∈ Icc θ 1, a.run u ∉ e.near ρ
  far₂ : ∀ u ∈ Icc τ 1, a.run u ∉ e.near ℓ

theorem wall_time (ha : a.Simple) (h0 : a.start = tip e) (hf : a.finish ∉ e.near ρ) (hr : a.trace ∩ e.near ρ ⊆ closure s.physicalRay) :
    ∃ θ ∈ I, 0 < θ ∧ a.run θ ∈ extendedLevel e ρ ∧ (∀ u ∈ Ico 0 θ, a.run u ∈ e.near ρ) ∧ (∀ u ∈ Icc 0 θ, a.run u ∈ closure s.physicalRay) ∧
      ∀ u ∈ Icc θ 1, a.run u ∉ e.near ρ := by
  obtain ⟨θ, hθ, h1, h2, h3, h4⟩ := on_wall ha h0 hf hr
  refine ⟨θ, hθ, h1, ?_, h2, h3, h4⟩
  obtain ⟨v, hv, h5⟩ := meets h0 hθ (h4 θ ⟨le_rfl, hθ.2⟩)
  rcases hv.2.lt_or_eq with h6 | h6
  · exact absurd h5 (not_level (h2 v ⟨hv.1, h6⟩))
  · rw [← h6]; exact h5

theorem wl_of (hρ : ℓ < ρ) (ha : a.Simple) (h0 : a.start = tip e) (hf : ∀ d, a.finish ∉ e.near d) (hr : a.trace ∩ e.near ℓ ⊆ closure s.physicalRay) :
    ∃ θ τ, Wl e s ρ ℓ a θ τ := by
  obtain ⟨θ, hθ, a1, a2, a3, a4, a5⟩ := wall_time ha h0 (hf ρ) ((inter_subset_inter_right _ (N10_9Fin.near_mono hρ.le)).trans hr)
  obtain ⟨τ, hτ, b1, b2, b3, b4, b5⟩ := wall_time ha h0 (hf ℓ) hr
  have lt : θ < τ := not_le.1 fun k => b5 θ ⟨k, hθ.2⟩ (level_near hρ a2)
  refine ⟨θ, τ, a1, lt, lt_of_le_of_ne hτ.2 fun k => hf (ℓ - 1) ?_, a2, b2, b4, a3, b3, a5, b5⟩
  have := level_near (r := ℓ - 1) (by linarith) b2
  rwa [k] at this

theorem Wl.memθ (h : Wl e s ρ ℓ a θ τ) : θ ∈ I := ⟨h.θ0.le, (h.lt.trans h.τ1).le⟩
theorem Wl.memτ (h : Wl e s ρ ℓ a θ τ) : τ ∈ I := ⟨(h.θ0.trans h.lt).le, h.τ1.le⟩

/-- **The piece is that of every other such curve**, in particular of the ray. -/
theorem wl_eq (h : Wl e s ρ ℓ a θ τ) (h' : Wl e s ρ ℓ b θ' τ') (ha : a.Simple) (hb : b.Simple) (h0 : b.start = a.start)
    (hr : closure s.physicalRay ⊆ b.trace) : seg b.run θ' τ' = seg a.run θ τ := by
  have ca := N11_3Fin.run_cont a
  have cb := N11_3Fin.run_cont b
  have τI := h.memτ
  have k := N11_4Sdy.back ha cb hb h0 (h.θ0.trans h.lt) h.τ1.le (fun u hu => hr (h.ray u hu)) ⟨τI.1, le_rfl⟩ h'.memτ
    (ray_unique (h.ray τ ⟨τI.1, le_rfl⟩) (h'.ray τ' ⟨h'.memτ.1, le_rfl⟩) h.at₂ h'.at₂)
  obtain ⟨u, hu, e1, -, e2⟩ := seg_move cb ca I0 h'.memτ I0 τI τI.1 k ⟨h'.θ0.le, h'.lt.le⟩
  have e3 : a.run θ = a.run u := by
    rw [← e1]; exact ray_unique (h.ray θ ⟨h.θ0.le, h.lt.le⟩) (h'.ray θ' ⟨h'.θ0.le, h'.lt.le⟩) h.at₁ h'.at₁
  rw [e2, ha h.memθ (mem_I I0 τI hu) e3]

/-- How the piece is cut out. -/
theorem wl_cut (h : Wl e s ρ ℓ a θ τ) :
    (a.after (a.through (extendedLevel e ρ))).through (extendedLevel e ℓ) = seg a.run θ τ := by
  have ca := N11_3Fin.run_cont a
  have e1 : a.through (extendedLevel e ρ) = seg a.run 0 θ := by
    conv_lhs => rw [seg_run a]
    exact through_level ca I0 I1 h.memθ h.at₁ h.near₁
  have e2 : a.after (seg a.run 0 θ) = seg a.run θ 1 := by
    have := rest_up ca I0 I1 h.memθ
    rwa [← seg_run a] at this
  rw [e1, e2]
  exact through_level ca h.memθ I1 ⟨h.lt.le, h.τ1.le⟩ h.at₂ h.near₂

end IGBlueprint.Lib.N11_4Srm
