import IGBlueprint.Lib.N11_4SsaPos
import IGBlueprint.Lib.N11_4SdjSet
import IGBlueprint.Lib.N11_4SsnMid

/-! # Node 11.4, the middle of a walk: the path before the first stroke, in the box

`front_out`: at a boxed end the path up to the crossing is the part of the front up to its last visit of `v`, and the crossing runs from `v` to the inner part of the box. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Srd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Rdj
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdj IGBlueprint.Lib.N11_4Sdm
open Strand (Based)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt}

theorem crosses {F : BoxData} {N : ℕ} {H : ℝ} (hV : N11_4R.boxValid F N H) {c : Curve} (hc : c ∈ F.K) :
    c.start ∈ F.box.v ∧ c.finish ∈ F.box.w ∧ c.trace ⊆ F.box.F '' {z ∈ EndBox.strip | z.re ∈ Icc 0 2} := hV.2.2.2.2.2.2.2.1 c hc |>.2

/-- **The path before the crossing**, the two ends of the crossing. -/
theorem front_out (G : Geo Φ) (ok : Φ.OK (1000 * Φ.L)) (B : Based Φ.p Φ.L A Φ.a Φ.J₀) (h : Ready Φ N₀ B₀ z) (hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u) :
    (Φ.J₀.edge Φ.J₀.h Φ.s).front (zoomEnd Φ.a (Φ.h Φ.a) (Φ.path (way z.u z.m))) ∧
      zm Φ.a (Φ.h Φ.a) '' z.u.2.trace ⊆ ((Φ.J₀.edge Φ.J₀.h Φ.s).box.toV (zoomEnd Φ.a (Φ.h Φ.a) (Φ.path (way z.u z.m)))).trace ∧
      zm Φ.a (Φ.h Φ.a) z.u.1.start ∈ (Φ.J₀.edge Φ.J₀.h Φ.s).box.v ∧
      zm Φ.a (Φ.h Φ.a) z.u.1.finish ∈ (Φ.J₀.edge Φ.J₀.h Φ.s).box.F '' {z ∈ EndBox.frame | 3 / 2 ≤ z.re ∧ z.re ≤ 4 ∧ |z.im| ≤ 3 / 2} := by
  set c := way z.u z.m with hc
  have cr := N11_3Fin.run_cont c
  have ic : InjOn c.run I := h.way.simple
  have dep := h.way.dep
  have fr := dep.boxed hb
  refine ⟨fr, ?_⟩
  obtain ⟨τ, hτ, wτ, ow, e1⟩ := path_times G dep.hit
  obtain ⟨g1, g2⟩ := act_box hb
  have O := G.tube Φ.a g2
  have hB : (lbl Φ Φ.a).B.valid := O.box
  have hw' : Φ.J₀.e.wallValue (Φ.J₀.p.wall Φ.s) ≠ 0 := by rw [B.prof, B.at_]; exact g2
  have k7 : (Φ.J₀.edge Φ.J₀.h Φ.s).box = (lbl Φ Φ.a).B := by
    rw [show lbl Φ Φ.a = _ from ok.tied₀.edges Φ.s]; exact (B.ok.models.edgeBox Φ.J₀.h Φ.s hw').box
  have cz : ContinuousOn (fun u => zm Φ.a (Φ.h Φ.a) (c.run u)) I := zcont _ _ cr
  rw [e1, zseg _ _ cr I0 hτ] at fr ⊢
  obtain ⟨-, -, fr3, -, fr5⟩ := fr
  change (Φ.J₀.edge Φ.J₀.h Φ.s).box.crossing _ ∈ (Φ.J₀.edge Φ.J₀.h Φ.s).K at fr3
  obtain ⟨-, c2, c3⟩ := crosses (B.ok.models.edgeBox Φ.J₀.h Φ.s hw').valid fr3
  have fr6 := fr5.1
  change ((Φ.J₀.edge Φ.J₀.h Φ.s).box.toV _).finish ∈ (Φ.J₀.edge Φ.J₀.h Φ.s).box.v at fr6
  rw [k7] at fr6 c2 c3 ⊢
  rw [(V_act g1).2] at wτ ow
  have hw : (lbl Φ Φ.a).B.toW (seg (fun u => zm Φ.a (Φ.h Φ.a) (c.run u)) 0 1) = seg (fun u => zm Φ.a (Φ.h Φ.a) (c.run u)) 0 τ :=
    hit_up cz I0 I1 hτ (w_closed hB) (fun u hu _ h1 h2 => ow u hu h1 (mem_gateW.2 h2)) (mem_gateW.1 wτ)
  obtain ⟨σ, T, hσ, hT, -, oT, a1, a2, a3, -⟩ := cut_times hB cz
  have eT : T = τ := (zinj _ _ ic) hT hτ (seg_finish cz cz I0 hτ I0 hT (hw.symm.trans a1)).2.symm
  subst eT
  rw [← hw, crossing_toW hB, a2] at c2 c3
  rw [← hw, toV_toW hB, a3] at fr6 ⊢
  have hσI := mem_I I0 hT hσ
  rw [(seg_ends cz I0 hσI).2] at fr6
  have vσ : c.run σ ∈ Φ.V Φ.a := by rw [(V_act g1).1]; exact mem_gate.2 fr6
  obtain ⟨e2, e3⟩ := cross_eq G hT hσ vσ (fun u hu h1 h2 h3 => oT u hu h1 h2 (by rw [(V_act g1).1] at h3; exact mem_gate.1 h3)) e1
  have f1 : z.u.1 = seg c.run σ T := by rw [← e2, ← h.way.front]; rfl
  have f2 : z.u.2 = seg c.run 0 σ := by rw [← e3, ← h.way.front]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [f2]
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨u, hu, rfl⟩ := (seg_mem cr I0 hσI hσI.1).1 hq
    exact (seg_mem cz I0 hσI hσI.1).2 ⟨u, hu, rfl⟩
  · rw [f1, (seg_ends cr hσI hT).1]; exact fr6
  · rw [f1, (seg_ends cr hσI hT).2]
    have k1 : zm Φ.a (Φ.h Φ.a) (c.run T) ∈ (seg (fun u => zm Φ.a (Φ.h Φ.a) (c.run u)) σ T).trace := (seg_mem cz hσI hT hσ.2).2 ⟨T, ⟨hσ.2, le_rfl⟩, rfl⟩
    rw [(seg_ends cz hσI hT).2] at c2
    obtain ⟨p, ⟨p1, p2⟩, e⟩ := c3 k1
    obtain ⟨p', ⟨q1, q2⟩, e'⟩ := c2
    have : p' = p := hB.2.1 q1 p1.1 (e'.trans e.symm)
    subst this
    exact ⟨p', ⟨p1.1, by rw [q2]; norm_num, by rw [q2]; norm_num, by linarith [p1.2]⟩, e⟩

end IGBlueprint.Lib.N11_4Srd
