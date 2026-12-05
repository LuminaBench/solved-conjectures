import MaskDefs
namespace Cert23
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
def ext17673 (x : B) : Bool := (x.cpop == 6) && ((x &&& 17673).cpop ≤ 2) && ((x &&& 35346).cpop ≤ 2) && ((x &&& 70692).cpop ≤ 2) && ((x &&& 141384).cpop ≤ 2) && ((x &&& 282768).cpop ≤ 2) && ((x &&& 294981).cpop ≤ 2) && ((x &&& 565536).cpop ≤ 2) && ((x &&& 589962).cpop ≤ 2) && ((x &&& 659969).cpop ≤ 2) && ((x &&& 1050785).cpop ≤ 2) && ((x &&& 1131072).cpop ≤ 2) && ((x &&& 1179924).cpop ≤ 2) && ((x &&& 1319938).cpop ≤ 2) && ((x &&& 2101570).cpop ≤ 2) && ((x &&& 2170897).cpop ≤ 2) && ((x &&& 2262144).cpop ≤ 2) && ((x &&& 2359848).cpop ≤ 2) && ((x &&& 2639876).cpop ≤ 2) && ((x &&& 4203140).cpop ≤ 2) && ((x &&& 4341794).cpop ≤ 2) && ((x &&& 4524288).cpop ≤ 2) && ((x &&& 4719696).cpop ≤ 2) && ((x &&& 5279752).cpop ≤ 2)
end Cert23
