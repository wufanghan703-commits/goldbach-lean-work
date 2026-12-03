import json,sys
skip={'L-goldbach-cut-ef1c9219e04f076f20f9d009','L-goldbach-cut-f4329697d080a9cd3944119f','L-goldbach-cut-73f1b6c935ac7655feb030ce','L-goldbach-cut-15aca350dd6927857b709c4b','L-goldbach-cut-c02ebd2f4253e25057ede0af','L-goldbach-cut-ed80da70d3c644513f4027b1','L-goldbach-cut-b9dbb5de436a0862e7249fdd','L-goldbach-cut-3be71a113399988b27353280','L-goldbach-cut-756d10db76cd43da7f0162e7','L-goldbach-cut-6a20d180faa8b7ab9edfa35d','L-goldbach-cut-c324835e7d094a04dcfb958b','L-goldbach-cut-ea2aa443fbc100c13158fab1','L-goldbach-cut-b62b3b50721d14457d8c8ba3','L-goldbach-cut-d114212d6c52bf3acc0a2d0c','L-goldbach-cut-3aec08a6b4a84fa39edeaee5','L-goldbach-cut-ee65927f1e161cd7bc31d1be'}
d=json.load(open(sys.argv[1],encoding='utf-8-sig'))
ids=[t['id'] for t in d['tasks'] if t['id'].startswith('L-goldbach-cut-') and t['id'] not in skip][:6]
print(' '.join(ids))
