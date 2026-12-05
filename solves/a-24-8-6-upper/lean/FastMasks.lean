import ChooseMasks
import Groups17673
import Groups18513
import Mask17673
import Mask18513
namespace Cert23
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
def strip (w : B) : B := w &&& (w-1)
theorem small1 (w : B) (h : w.cpop ≤ 1) : (strip w == 0) = true := by
  change w.cpop.toNat ≤ 1 at h
  have cases : w.cpop.toNat=0 ∨ w.cpop.toNat=1 := by omega
  rcases cases with hw|hw
  · exact walk_complete (fun w => strip w == 0) 0 (by decide +kernel) w hw
  · exact walk_complete (fun w => strip w == 0) 1 (by decide +kernel) w hw
theorem small2 (w : B) (h : w.cpop ≤ 2) : (strip (strip w) == 0) = true := by
  change w.cpop.toNat ≤ 2 at h
  have cases : w.cpop.toNat=0 ∨ w.cpop.toNat=1 ∨ w.cpop.toNat=2 := by omega
  rcases cases with hw|hw|hw
  · exact walk_complete (fun w => strip (strip w) == 0) 0 (by decide +kernel) w hw
  · exact walk_complete (fun w => strip (strip w) == 0) 1 (by decide +kernel) w hw
  · exact walk_complete (fun w => strip (strip w) == 0) 2 (by decide +kernel) w hw
def fast0 (x : B) := ((x &&& x.rotateRight 1) == 0) && (strip (x &&& x.rotateRight 1) == 0) && (strip (x &&& x.rotateRight 2) == 0) && (strip (x &&& x.rotateRight 3) == 0) && (strip (x &&& x.rotateRight 4) == 0) && (strip (x &&& x.rotateRight 5) == 0) && (strip (x &&& x.rotateRight 6) == 0) && (strip (x &&& x.rotateRight 7) == 0) && (strip (x &&& x.rotateRight 8) == 0) && (strip (x &&& x.rotateRight 9) == 0) && (strip (x &&& x.rotateRight 10) == 0) && (strip (x &&& x.rotateRight 11) == 0)
theorem quick0 (x : B) (h : sid x) : fast0 x := by
  simp only [sid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] at h
  rcases h with ⟨size,adj,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11⟩
  simp only [fast0,Bool.and_eq_true,and_assoc]
  exact ⟨beq_iff_eq.mpr adj,small1 _ a1,small1 _ a2,small1 _ a3,small1 _ a4,small1 _ a5,small1 _ a6,small1 _ a7,small1 _ a8,small1 _ a9,small1 _ a10,small1 _ a11⟩
def test0 (x : B) := !fast0 x || (orbit17673 x || orbit18513 x)
def fast17673 (x : B) := (strip (strip (x &&& 17673)) == 0) && (strip (strip (x &&& 35346)) == 0) && (strip (strip (x &&& 70692)) == 0) && (strip (strip (x &&& 141384)) == 0) && (strip (strip (x &&& 282768)) == 0) && (strip (strip (x &&& 294981)) == 0) && (strip (strip (x &&& 565536)) == 0) && (strip (strip (x &&& 589962)) == 0) && (strip (strip (x &&& 659969)) == 0) && (strip (strip (x &&& 1050785)) == 0) && (strip (strip (x &&& 1131072)) == 0) && (strip (strip (x &&& 1179924)) == 0) && (strip (strip (x &&& 1319938)) == 0) && (strip (strip (x &&& 2101570)) == 0) && (strip (strip (x &&& 2170897)) == 0) && (strip (strip (x &&& 2262144)) == 0) && (strip (strip (x &&& 2359848)) == 0) && (strip (strip (x &&& 2639876)) == 0) && (strip (strip (x &&& 4203140)) == 0) && (strip (strip (x &&& 4341794)) == 0) && (strip (strip (x &&& 4524288)) == 0) && (strip (strip (x &&& 4719696)) == 0) && (strip (strip (x &&& 5279752)) == 0)
theorem quick17673 (x : B) (h : ext17673 x) : fast17673 x := by
  simp only [ext17673,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] at h
  rcases h with ⟨size,a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22⟩
  simp only [fast17673,Bool.and_eq_true,and_assoc]
  exact ⟨small2 _ a0,small2 _ a1,small2 _ a2,small2 _ a3,small2 _ a4,small2 _ a5,small2 _ a6,small2 _ a7,small2 _ a8,small2 _ a9,small2 _ a10,small2 _ a11,small2 _ a12,small2 _ a13,small2 _ a14,small2 _ a15,small2 _ a16,small2 _ a17,small2 _ a18,small2 _ a19,small2 _ a20,small2 _ a21,small2 _ a22⟩
def test17673 (x : B) := !fast17673 x || gs17673.flatten.contains x
def fast18513 (x : B) := (strip (strip (x &&& 18513)) == 0) && (strip (strip (x &&& 37026)) == 0) && (strip (strip (x &&& 74052)) == 0) && (strip (strip (x &&& 148104)) == 0) && (strip (strip (x &&& 296208)) == 0) && (strip (strip (x &&& 331785)) == 0) && (strip (strip (x &&& 525445)) == 0) && (strip (strip (x &&& 592416)) == 0) && (strip (strip (x &&& 663570)) == 0) && (strip (strip (x &&& 1050890)) == 0) && (strip (strip (x &&& 1090049)) == 0) && (strip (strip (x &&& 1184832)) == 0) && (strip (strip (x &&& 1327140)) == 0) && (strip (strip (x &&& 2101780)) == 0) && (strip (strip (x &&& 2180098)) == 0) && (strip (strip (x &&& 2228513)) == 0) && (strip (strip (x &&& 2369664)) == 0) && (strip (strip (x &&& 2654280)) == 0) && (strip (strip (x &&& 4203560)) == 0) && (strip (strip (x &&& 4360196)) == 0) && (strip (strip (x &&& 4457026)) == 0) && (strip (strip (x &&& 4739328)) == 0) && (strip (strip (x &&& 5308560)) == 0)
theorem quick18513 (x : B) (h : ext18513 x) : fast18513 x := by
  simp only [ext18513,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] at h
  rcases h with ⟨size,a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22⟩
  simp only [fast18513,Bool.and_eq_true,and_assoc]
  exact ⟨small2 _ a0,small2 _ a1,small2 _ a2,small2 _ a3,small2 _ a4,small2 _ a5,small2 _ a6,small2 _ a7,small2 _ a8,small2 _ a9,small2 _ a10,small2 _ a11,small2 _ a12,small2 _ a13,small2 _ a14,small2 _ a15,small2 _ a16,small2 _ a17,small2 _ a18,small2 _ a19,small2 _ a20,small2 _ a21,small2 _ a22⟩
def test18513 (x : B) := !fast18513 x || gs18513.flatten.contains x
end Cert23
