import IGBlueprint.Lib.N11_4SrmCom
import IGBlueprint.Lib.N11_4SdoFlk
import IGBlueprint.Lib.N11_4SrlTxt

/-! # Node 11.4, the middle of a walk: `ReadXStep`, the piece of the middle at the second end

`pc_slab`, `pc_ini`: the piece of `Pc` as a slab, and in the family. `mid_pc`: the times of a middle at the end `b`. `readXStep`: **`N11_4Srl.ReadXStep`** (the corrected text); `readXStep_old`: the text of
`N11_4SqmDefs`, by `at_new`. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Srm

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sqg IGBlueprint.Lib.N11_4Sqm IGBlueprint.Lib.N11_4Srb
open IGBlueprint.Lib.N11_4Sdj (oth dir dir_cont dir_inj dir_ends mem_I zcont zinj zoom_outward level_closed prefix_seg)
open Strand (Based)

local notation "I" => unitInterval

/-! ### The piece as a slab -/

section
variable {A : ArcLabel} {e : End} {c : Curve} {K : Set Curve} {N C : Set Sph} {σ τ η d t L κ : ℝ}

theorem hat_seg (e : End) (d : ℝ) (c : Curve) : zoomEnd e d (e.outward c) = seg (fun u => zm e d (dir true e c.run u)) 0 1 := by
  rw [out_run, zoom_seg e d (dir_cont (N11_3Fin.run_cont c)) I0 I1]

theorem zm_shift (e : End) (d t : ℝ) (q : Sph) : zm e (-t) (zm e (d + t) q) = zm e d q := by
  rw [zm_add]; congr 1; ring

theorem pc_slab (P : Pc A e L K (dir true e c.run) d t κ σ τ η) (ht : t ≤ 0) (hκ : 8 * L ≤ κ + t)
    (hN : (movedTo e t (A.B.toV (e.outward (zoomEnd e (d + t) c)))).trace ⊆ N) (hC : ∀ p ∈ closure half, p ∉ e.near (-(6 * L)) → p ∈ C) :
    (∃ a b, Slab N C (zoomEnd e d (e.outward c)) (seg (fun u => zm e d (dir true e c.run u)) σ τ) a b ∧
      ∀ r ∈ Ico 0 b, (zoomEnd e d (e.outward c)).run r ∈ e.near (-κ)) ∧
    ∀ u ∈ I, ∀ v ∈ I, u ≤ v → (zoomEnd e d (e.outward c)).run u ∉ e.near (-κ) → (zoomEnd e d (e.outward c)).run v ∉ e.near (-(6 * L)) := by
  have cd := zcont e d P.cont
  have ct := zcont e (d + t) P.cont
  have τI : τ ∈ I := ⟨P.σ0.le.trans P.στ.le, P.τ1.le⟩
  have σI : σ ∈ I := P.las.mem
  have la : ∀ u ∈ I, ∀ v ∈ I, u ≤ v → zm e d (dir true e c.run u) ∉ e.near (-κ) → zm e d (dir true e c.run v) ∉ e.near (-(6 * L)) := by
    intro u hu v hv huv h k
    refine P.late u hu v hv huv (fun k1 => h (N10_9Fin.near_mono (by linarith) (shift_near.1 k1))) (shift_near.2 (N10_9Fin.near_mono (by linarith) k))
  rw [hat_seg]
  refine ⟨?_, late_run cd la⟩
  have hn : ∀ u ∈ Icc 0 σ, zm e d (dir true e c.run u) ∈ N := by
    intro u hu
    refine hN ?_
    rw [show e.outward (zoomEnd e (d + t) c) = _ from N11_4Sdj.out_zoom P.cont (out_run e c), P.toV, moved_eq, zoom_seg e (-t) ct I0 σI]
    exact (seg_mem (zcont e (-t) ct) I0 σI σI.1).2 ⟨u, hu, zm_shift e d t _⟩
  obtain ⟨a, b, S, h⟩ := slab_of (C := C) cd (zinj e d P.inj) P.σ0 P.στ P.τ1 hn fun u hu =>
    hC _ (N6_5.dilation_mapsTo_closure_half (Real.exp_pos _) (P.half u ⟨τI.1.trans hu.1, hu.2⟩)) (la τ τI u ⟨τI.1.trans hu.1, hu.2⟩ hu.1 fun k => not_level k P.level)
  exact ⟨a, b, S, h _ P.near⟩

theorem pc_ini (P : Pc A e L K (dir true e c.run) d t κ σ τ η) : Ini (movedTo e t '' K) (seg (fun u => zm e d (dir true e c.run u)) σ τ) := by
  have ct := zcont e (d + t) P.cont
  have σI : σ ∈ I := P.las.mem
  have ηI : η ∈ I := ⟨P.σ0.le.trans (P.στ.le.trans P.τη), P.η1⟩
  refine ⟨_, ⟨_, P.arc, rfl⟩, ?_⟩
  rw [moved_eq, zoom_seg e (-t) ct σI ηI]
  simp only [zm_shift]
  exact (prefix_seg (zcont e d P.cont) σI ηI (P.στ.le.trans P.τη)).2 ⟨τ, ⟨P.στ.le, P.τη⟩, rfl⟩
end

/-! ### The middle at the end `b` -/

variable {S : Scheme} {Φ : Strand S} {x x' : Curve} {N C : Set Sph} {K₁ K₂ : Set Curve}

theorem ini_mono {K K' : Set Curve} (h : K ⊆ K') {a : Curve} : Ini K a → Ini K' a := fun ⟨c, hc, h'⟩ => ⟨c, h hc, h'⟩

theorem off_mem {J : Junction} (h : J.OK) : -J.L ≤ off J ∧ off J ≤ 0 := by
  obtain ⟨h1, h2⟩ := N11_4Rfl.lag_mem h
  have e : off J = -N11_4Rfl.lag J := by unfold off N11_4Rfl.lag; ring
  rw [e]; constructor <;> linarith

theorem deep_off (E : N11_4Srl.At Φ N C K₁ K₂) : Φ.h Φ.b + off Φ.J₁ = Φ.D₁ + Φ.J₁.a * Φ.J₁.L := by
  rw [show Φ.h Φ.b = Φ.J₁.deep Φ.D₁ from E.ok.tied₁.deep]
  unfold off Junction.deep; ring

theorem nk_eq (E : N11_4Srl.At Φ N C K₁ K₂) (c : Curve) :
    nk Φ c = (Φ.b.outward (zoomEnd Φ.b (Φ.h Φ.b) c)).through (extendedLevel Φ.b (-(20 * Φ.L))) := by
  unfold nk Junction.nearArc
  rw [← show Φ.h Φ.b = Φ.J₁.deep Φ.D₁ from E.ok.tied₁.deep, E.based.at_, E.based.len]

theorem mid_uses (E : N11_4Srl.At Φ N C K₁ K₂) (hx : x ∈ Φ.mids false) : (Φ.J₁.A.mid Φ.J₁.i).fits Φ.b (Φ.h Φ.b + off Φ.J₁) false x := by
  have hf := hx.2 Φ.b
  rw [E.ok.tied₁.label, E.ok.tied₁.height, ← deep_off E] at hf
  exact hf

/-- **The times of the middle.** -/
theorem mid_pc (E : N11_4Srl.At Φ N C K₁ K₂) (hx : x ∈ Φ.mids false) : ∃ σ τ η,
    Pc (Φ.J₁.A.mid Φ.J₁.i) Φ.b Φ.L (Φ.J₁.midK Φ.J₁.i) (dir true Φ.b x.run) (Φ.h Φ.b) (off Φ.J₁) (9 * Φ.L) σ τ η := by
  have ok := E.based.ok
  have L0 := E.geo.pos
  have hu := mid_uses E hx
  obtain ⟨o1, o2⟩ := off_mem ok
  have v := ok.valid.1 Φ.J₁.i
  have hT := (ok.models.midThrough Φ.J₁.i).1
  have hK : ∀ y ∈ Φ.J₁.midK Φ.J₁.i, Staged Φ.J₁.e Φ.J₁.L y := fun y hy => ((ok.central.midCompact Φ.J₁.i).2 y hy).2.2.2.2.1
  have hc := ok.central.midArc Φ.J₁.i (zoomEnd Φ.b (Φ.h Φ.b + off Φ.J₁) x)
    ⟨N11_4.half_zoom hx.1.1 _ _, N11_4.simple_zoom hx.1.1 hx.1.2.1 _ _, by rw [E.based.at_]; exact hu⟩
  rw [E.based.at_, E.based.len] at v hT hK hc
  rw [E.based.len] at o1
  have h80 := E.geo.deep Φ.b
  exact pc_of v L0 hx.1.2.1 hx.1.1 hu hT hK hc o1 o2 (by linarith) (by linarith) (by linarith)

/-- The piece is read from the key. -/
theorem rdX_seg (E : N11_4Srl.At Φ N C K₁ K₂) {σ τ η : ℝ}
    (P : Pc (Φ.J₁.A.mid Φ.J₁.i) Φ.b Φ.L (Φ.J₁.midK Φ.J₁.i) (dir true Φ.b x.run) (Φ.h Φ.b) (off Φ.J₁) (9 * Φ.L) σ τ η) :
    rdX Φ.J₁ (nk Φ x) = seg (fun u => zm Φ.b (Φ.h Φ.b) (dir true Φ.b x.run u)) σ τ := by
  rw [← P.key, nk_eq E, zoom_outward, out_run]
  unfold rdX
  rw [E.based.at_, E.based.len, moved_eq, moved_eq, neg_neg]

theorem far_las (E : N11_4Srl.At Φ N C K₁ K₂) (hx : x ∈ Φ.mids false) (e : End) :
    ∃ σ', Las e (Φ.C.mCut Φ.L Φ.D false e) (dir true e x.run) σ' := by
  have L0 := E.geo.pos
  obtain ⟨σ', T, h1, h2, h3, h4, h5, h6, h7⟩ := use_times ((E.geo.val e).1 (Φ.C.i e)) L0 hx.1.2.1 hx.1.1 (hx.2 e)
  refine ⟨σ', use_las ?_ h1 h2 h3 h6 h7⟩
  have h8 := E.ok.deep
  have h9 : 0 ≤ (Φ.C.x e : ℝ) * Φ.L := mul_nonneg (Nat.cast_nonneg _) L0.le
  show _ ≤ Φ.D + (Φ.C.x e : ℝ) * Φ.L
  linarith

/-- **The piece is that of the record.** -/
theorem rdX_rec (E : N11_4Srl.At Φ N C K₁ K₂) (hx : x ∈ Φ.mids false) :
    rdX Φ.J₁ (nk Φ x) = (zoomEnd Φ.b (Φ.h Φ.b) (Φ.b.outward (Φ.C.middle Φ.L Φ.D false x))).through (extendedLevel Φ.b (-(9 * Φ.L))) ∧
      up Φ Φ.b '' (rdX Φ.J₁ (nk Φ x)).trace ⊆ (Φ.C.middle Φ.L Φ.D false x).trace := by
  obtain ⟨σ, τ, η, P⟩ := mid_pc E hx
  obtain ⟨σ', l⟩ := far_las E hx (oth Φ.b)
  have he : Φ.C.mCut Φ.L Φ.D false Φ.b = (Φ.J₁.A.mid Φ.J₁.i).gate Φ.b (Φ.h Φ.b + off Φ.J₁) := by
    rw [deep_off E, ← E.ok.tied₁.height, ← E.ok.tied₁.label]; rfl
  have r := pc_rec P hx.1.2.1 (by linarith [E.geo.deep Φ.b, E.geo.pos]) (N11_4Sdp.mCut_closed E.geo.val) he l
  rw [N14_1.centralRecordRead_eq _ hx.1.2.1, ← rdX_seg E P] at r
  exact r

theorem readX (E : N11_4Srl.At Φ N C K₁ K₂) (hx : x ∈ Φ.mids false) : ReadX Φ N C K₁ x := by
  obtain ⟨σ, τ, η, P⟩ := mid_pc E hx
  have ok := E.based.ok
  obtain ⟨o1, o2⟩ := off_mem ok
  rw [E.based.len] at o1
  have L0 := E.geo.pos
  have hN := E.nest.mid (zoomEnd Φ.b (Φ.h Φ.b + off Φ.J₁) x)
    ⟨N11_4.half_zoom hx.1.1 _ _, N11_4.simple_zoom hx.1.1 hx.1.2.1 _ _, by rw [E.based.at_]; exact mid_uses E hx⟩
  have hC := E.nest.low
  rw [E.based.at_] at hN hC
  rw [E.based.len] at hC
  obtain ⟨⟨a, b, S, -⟩, -⟩ := pc_slab P o2 (by linarith) hN hC
  have hi := pc_ini P
  rw [← rdX_seg E P] at S hi
  refine ⟨⟨a, b, S⟩, ini_mono ?_ hi, (rdX_rec E hx).2⟩
  rintro _ ⟨c, hc, rfl⟩
  have := E.nest.mem₁ c hc
  rwa [E.based.at_] at this

theorem rdX_meas {J : Junction} (h : J.OK) : Measurable (rdX J) := by
  have e : rdX J = fun n => (zoomEnd J.e (-off J) ((J.A.mid J.i).B.fromV (zoomEnd J.e (off J) n))).through (extendedLevel J.e (-(9 * J.L))) := by
    funext n; unfold rdX; rw [moved_eq, moved_eq, neg_neg]
  rw [e]
  exact (N37_3.measurable_through (level_closed _ _)).comp ((zoom_meas _ _).comp ((N14_1FinTrc.measurable_fromV (h.valid.1 J.i).1).comp (zoom_meas _ _)))

/-- **B2. The middle.** -/
theorem readXStep : N11_4Srl.ReadXStep :=
  ⟨fun _ h => rdX_meas h, fun _ _ _ _ _ E => ⟨fun _ hx => readX E hx, fun x hx x' hx' he => by
    rw [(rdX_rec E hx).1, (rdX_rec E hx').1, he]⟩⟩

/-- The corrected clauses ask for less. -/
theorem at_new (E : N11_4Sqm.At Φ N C K₁ K₂) : N11_4Srl.At Φ N C K₁ K₂ :=
  ⟨E.geo, E.based, E.ok, ⟨E.nest.setup, E.nest.top, E.nest.low, fun h c hc _ => E.nest.box h c hc, E.nest.mid, E.nest.edge, E.nest.ray, E.nest.mem₁,
    fun h _ hc => E.nest.mem₂.1 h hc.1, E.nest.mem₂.2⟩⟩

theorem readXStep_old : N11_4Sqm.ReadXStep := ⟨readXStep.1, fun Φ N C K₁ K₂ E => readXStep.2 Φ N C K₁ K₂ (at_new E)⟩

end IGBlueprint.Lib.N11_4Srm
